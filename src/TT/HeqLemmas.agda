
open import OpsNotation
open import HEq
open import Either

open import TT.Syntax
open import TT.Typing
open import TT.HEq
open import TT.Telescope
open import TT.OpsLemmas

module TT.HeqLemmas where

typ-≡-of-≅
  : {Γ : Ctx}   → Γ ⊢
  → {A : Typ Γ}
  → {B : Typ Γ} → Γ ⊢ B
  → A ≅ B
  → Γ ⊢ A ≡ B
typ-≡-of-≅ Γ⊢ ⊢B refl = refl Γ⊢ ⊢B

cast-typ-eqv
  : {Γ : Ctx}
  → {A B : Typ Γ}
  → {C D : Typ Γ}
  → A ≅ C → B ≅ D
  → Γ ⊢ A ≡ B
  → Γ ⊢ C ≡ D
cast-typ-eqv refl refl A≡B = A≡B

cast-trm-eqv
  : {Γ : Ctx}
  → {t u : Trm Γ} {A : Typ Γ}
  → {τ ω : Trm Γ} {B : Typ Γ}
  → t ≅ τ → u ≅ ω → A ≅ B
  → Γ ⊢ t ≡ u ∷ A
  → Γ ⊢ τ ≡ ω ∷ B
cast-trm-eqv refl refl refl t≡u = t≡u

cast-typ-typing
  : {Γ : Ctx}
  → {A : Typ Γ}
  → {B : Typ Γ}
  → A ≅ B
  → Γ ⊢ A
  → Γ ⊢ B
cast-typ-typing refl ⊢A = ⊢A

cast-trm-typing
  : {Γ : Ctx}
  → {t : Trm Γ} {A : Typ Γ}
  → {u : Trm Γ} {B : Typ Γ}
  → t ≅ u → A ≅ B
  → Γ ⊢ t ∷ A
  → Γ ⊢ u ∷ B
cast-trm-typing refl refl t∷ = t∷
