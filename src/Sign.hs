-- cardano-crypto-class 2.6 deprecates the raw serialisers and toMessageHash,
-- but they still give the bytes the builtins take.
{-# OPTIONS_GHC -Wno-deprecations #-}

{- | Keys, messages and signatures for the three signature builtins, signed
with cardano-crypto-class and then often damaged in a way the verification
rules care about.

They come in the order the builtins take them. Nothing here says whether a
check should give True, False or an error. The two machines have to agree.

The lengths of a hash's input are here too, since they meet the same bound.
-}
module Sign (Scheme (..), genSignatureArgs, genHashLength) where

import Cardano.Crypto.DSIGN
  ( EcdsaSecp256k1DSIGN
  , Ed25519DSIGN
  , SchnorrSecp256k1DSIGN
  , SignKeyDSIGN
  , deriveVerKeyDSIGN
  , genKeyDSIGN
  , rawSerialiseSigDSIGN
  , rawSerialiseVerKeyDSIGN
  , signDSIGN
  , toMessageHash
  )
import Cardano.Crypto.Seed (mkSeedFromBytes)
import Data.Bits (shiftL, shiftR, xor)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Maybe (fromMaybe)
import Test.QuickCheck (Gen, arbitrary, choose, elements, frequency, oneof, vectorOf)

data Scheme = Ed25519 | Ecdsa | Schnorr

type Triple = (ByteString, ByteString, ByteString)

-- 65536 and 65537 bytes sit either side of the bound in variants D and E.
genHashLength :: Gen Int
genHashLength = frequency [(2, pure 0), (2, pure 1), (2, pure 64), (2, pure 65536), (2, pure 65537), (4, choose (2, 300))]

-- Signing ---------------------------------------------------------------------

signed :: Scheme -> ByteString -> ByteString -> Triple
signed scheme seed msg = case scheme of
  Ed25519 ->
    let sk = genKeyDSIGN (mkSeedFromBytes seed) :: SignKeyDSIGN Ed25519DSIGN
     in (rawSerialiseVerKeyDSIGN (deriveVerKeyDSIGN sk), msg, rawSerialiseSigDSIGN (signDSIGN () msg sk))
  Ecdsa ->
    let sk = genKeyDSIGN (mkSeedFromBytes seed) :: SignKeyDSIGN EcdsaSecp256k1DSIGN
        hash = fromMaybe (error "the ECDSA message is not 32 bytes") (toMessageHash msg)
     in (rawSerialiseVerKeyDSIGN (deriveVerKeyDSIGN sk), msg, rawSerialiseSigDSIGN (signDSIGN () hash sk))
  Schnorr ->
    let sk = genKeyDSIGN (mkSeedFromBytes seed) :: SignKeyDSIGN SchnorrSecp256k1DSIGN
     in (rawSerialiseVerKeyDSIGN (deriveVerKeyDSIGN sk), msg, rawSerialiseSigDSIGN (signDSIGN () msg sk))

randomBytes :: Int -> Gen ByteString
randomBytes n
  | n > 5000 = BS.replicate n <$> arbitrary
  | otherwise = BS.pack <$> vectorOf n arbitrary

genMessage :: Scheme -> Gen ByteString
genMessage = \case
  Ecdsa -> randomBytes 32
  _ -> do
    n <- frequency [(2, pure 0), (2, pure 1), (2, pure 32), (2, pure 64), (1, pure 65535), (2, pure 65536), (2, pure 65537), (5, choose (2, 200))]
    randomBytes n

genSignatureArgs :: Scheme -> Gen Triple
genSignatureArgs scheme = do
  seed <- randomBytes 32
  msg <- genMessage scheme
  let t = signed scheme seed msg
  frequency $
    [(4, pure t)]
      <> map (fmap (\g -> g t)) common
      <> map (fmap (\g -> g t)) (specific scheme)

-- Damage ----------------------------------------------------------------------

type Damage = Triple -> Gen Triple

-- One byte changed.
flipByte :: ByteString -> Gen ByteString
flipByte bs
  | BS.null bs = pure bs
  | otherwise = do
      i <- choose (0, BS.length bs - 1)
      x <- choose (1, 255)
      pure (BS.take i bs <> BS.singleton (BS.index bs i `xor` x) <> BS.drop (i + 1) bs)

-- One byte shorter, or one longer.
offByOne :: ByteString -> Gen ByteString
offByOne bs
  | BS.null bs = pure (BS.singleton 0)
  | otherwise = oneof [pure (BS.init bs), pure (bs <> BS.singleton 0)]

onKey, onMsg, onSig :: (ByteString -> Gen ByteString) -> Damage
onKey f (k, m, s) = (\k' -> (k', m, s)) <$> f k
onMsg f (k, m, s) = (\m' -> (k, m', s)) <$> f m
onSig f (k, m, s) = (\s' -> (k, m, s')) <$> f s

common :: [(Int, Damage)]
common =
  [ (2, onKey flipByte)
  , (2, onMsg flipByte)
  , (2, onSig flipByte)
  , (2, onKey offByOne)
  , (2, onMsg offByOne)
  , (2, onSig offByOne)
  ]

specific :: Scheme -> [(Int, Damage)]
specific = \case
  Ed25519 ->
    [ (2, \(_, m, s) -> (\k -> (k, m, s)) <$> smallOrder)
    , (2, \(k, m, s) -> (\r -> (k, m, r <> BS.drop 32 s)) <$> smallOrder)
    , (2, \(_, m, _) -> (\k -> (k, m, k <> BS.replicate 32 0)) <$> smallOrder)
    , (2, \(k, m, s) -> pure (k, m, BS.take 32 s <> le 32 (fromLE (BS.drop 32 s) + edL)))
    , (1, \(_, m, s) -> (\k -> (k, m, s)) <$> randomBytes 32)
    ]
  Ecdsa ->
    [ (2, \(k, m, s) -> pure (k, m, BS.take 32 s <> be 32 (overflow (fromBE (BS.drop 32 s)))))
    , (2, \(k, m, s) -> pure (k, m, BS.take 32 s <> be 32 (secpN - fromBE (BS.drop 32 s))))
    , (1, \(k, m, s) -> pure (k, m, be 32 secpN <> BS.drop 32 s))
    , (1, \(_, m, s) -> (\k -> (k, m, s)) <$> ((<>) <$> elements [BS.singleton 2, BS.singleton 3] <*> randomBytes 32))
    , (1, \(_, m, s) -> (\k -> (k, m, s)) <$> ((<>) <$> elements [BS.singleton 0, BS.singleton 4, BS.singleton 5] <*> randomBytes 32))
    , (1, \(k, m, _) -> pure (k, m, BS.replicate 64 0))
    ]
  Schnorr ->
    [ (2, \(_, m, s) -> (\k -> (k, m, s)) <$> randomBytes 32)
    , (1, \(_, m, s) -> pure (BS.replicate 32 0, m, s))
    , (1, \(_, m, s) -> pure (BS.replicate 32 0xff, m, s))
    ]
  where
    -- s + n is past 2^256 for almost every s, so it is moved back into
    -- [n, 2^256), where a signature still has an s that is too large.
    overflow s
      | s + secpN < 2 ^ (256 :: Int) = s + secpN
      | otherwise = secpN + s `mod` (2 ^ (256 :: Int) - secpN)

-- The seven encodings libsodium refuses as a key or as R, with the sign bit
-- of x set half the time.
smallOrder :: Gen ByteString
smallOrder = do
  bs <- elements encodings
  signBit <- elements [False, True]
  pure (if signBit then BS.init bs <> BS.singleton (BS.last bs `xor` 0x80) else bs)
  where
    encodings =
      [ BS.replicate 32 0
      , BS.singleton 1 <> BS.replicate 31 0
      , BS.pack [0x26, 0xe8, 0x95, 0x8f, 0xc2, 0xb2, 0x27, 0xb0, 0x45, 0xc3, 0xf4, 0x89, 0xf2, 0xef, 0x98, 0xf0, 0xd5, 0xdf, 0xac, 0x05, 0xd3, 0xc6, 0x33, 0x39, 0xb1, 0x38, 0x02, 0x88, 0x6d, 0x53, 0xfc, 0x05]
      , BS.pack [0xc7, 0x17, 0x6a, 0x70, 0x3d, 0x4d, 0xd8, 0x4f, 0xba, 0x3c, 0x0b, 0x76, 0x0d, 0x10, 0x67, 0x0f, 0x2a, 0x20, 0x53, 0xfa, 0x2c, 0x39, 0xcc, 0xc6, 0x4e, 0xc7, 0xfd, 0x77, 0x92, 0xac, 0x03, 0x7a]
      ]
        <> [BS.singleton b <> BS.replicate 30 0xff <> BS.singleton 0x7f | b <- [0xec, 0xed, 0xee]]

-- Numbers ---------------------------------------------------------------------

-- The order of the Ed25519 base point, and of the secp256k1 group.
edL, secpN :: Integer
edL = 2 ^ (252 :: Int) + 27742317777372353535851937790883648493
secpN = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

le, be :: Int -> Integer -> ByteString
le n x = BS.pack [fromIntegral (x `shiftR` (8 * i)) | i <- [0 .. n - 1]]
be n x = BS.reverse (le n x)

fromLE, fromBE :: ByteString -> Integer
fromLE = BS.foldr (\b acc -> acc `shiftL` 8 + fromIntegral b) 0
fromBE = fromLE . BS.reverse
