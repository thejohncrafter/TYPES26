
module index where

open import Either
open import OpsNotation
open import HEq

open import TT.Syntax
open import TT.Typing

open import TT.HEq
open import TT.HeqLemmas
open import TT.Telescope
open import TT.OpsLemmas

open import TT.Admissibility.Wkn
open import TT.Admissibility.Sub
open import TT.Admissibility.Rew
open import TT.Admissibility

module Examples-Minimal where
  identity-typ : Typ ◆
  identity-typ = Π U (Π (E (` U z)) (E (` U (s z))))

  identity-trm : Trm ◆
  identity-trm = ƛ U ((Π (E (` U z)) (E (` U (s z))))) (ƛ (E (` U z)) ((E (` U (s z)))) (` (E (` U (s z))) z))

  ◆,U⊢   : ◆ , U ⊢
  ◆,U⊢U  : ◆ , U ⊢ U
  ◆,U⊢Ez : ◆ , U ⊢ E (` U z)

  ◆,U⊢ = [,] [◆] ([U] [◆])
  ◆,U⊢U = [U] ◆,U⊢
  ◆,U⊢Ez = [E] ◆,U⊢ ([`] ◆,U⊢ ◆,U⊢U (refl ◆,U⊢ ◆,U⊢U))

  ◆,U,Ez⊢    : ◆ , U , E (` U z) ⊢
  ◆,U,Ez⊢U   : ◆ , U , E (` U z) ⊢ U
  ◆,U,Ez⊢Esz : ◆ , U , E (` U z) ⊢ E (` U (s z))

  ◆,U,Ez⊢ = [,] ◆,U⊢ ◆,U⊢Ez
  ◆,U,Ez⊢U = [U] ◆,U,Ez⊢
  ◆,U,Ez⊢Esz = [E] ◆,U,Ez⊢ ([`] ◆,U,Ez⊢ ◆,U,Ez⊢U (refl ◆,U,Ez⊢ ◆,U,Ez⊢U))

  identity-typing : ◆ ⊢ identity-trm ∷ identity-typ
  identity-typing = [ƛ] [◆] ([U] [◆]) ([Π] ◆,U⊢ ◆,U⊢Ez ◆,U,Ez⊢Esz) ([ƛ] ◆,U⊢ ◆,U⊢Ez ◆,U,Ez⊢Esz ([`] ◆,U,Ez⊢ ◆,U,Ez⊢Esz (refl ◆,U,Ez⊢ ◆,U,Ez⊢Esz)))
