
open import OpsNotation
open import HEq

open import TT.Syntax

module TT.Typing where

data _⊢_≡_    : (Γ : Ctx) (A B : Typ Γ) → Set
data _⊢_≡_∷_  : (Γ : Ctx) (t u : Trm Γ) (A : Typ Γ) → Set

infix 4 _⊢_≡_
infix 4 _⊢_≡_∷_

data _⊢ : (Γ : Ctx) → Set
data _⊢_ : (Γ : Ctx) (A : Typ Γ) → Set
data _⊢_∷_ : (Γ : Ctx) (t : Trm Γ) (A : Typ Γ) → Set

infix 4 _⊢
infix 4 _⊢_
infix 4 _⊢_∷_

data _⊢_≡_ where
  -- generators: none at the moment

  -- reflexive closure
  refl : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → Γ ⊢ A ≡ A

  -- transitive closure
  trans : {Γ : Ctx}   → Γ ⊢
        → {A : Typ Γ} → Γ ⊢ A
        → {B : Typ Γ} → Γ ⊢ B
        → {C : Typ Γ} → Γ ⊢ C
        → Γ ⊢ A ≡ B
        → Γ ⊢ B ≡ C
        → Γ ⊢ A ≡ C

  -- symmetric closure
  symm : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {B : Typ Γ} → Γ ⊢ B
       → Γ ⊢ A ≡ B
       → Γ ⊢ B ≡ A

  -- congruence closure
  Π₁ : {Γ : Ctx}         → Γ ⊢
     → {A B : Typ Γ}     → Γ ⊢ A → Γ ⊢ B → Γ ⊢ A ≡ B
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → Γ ⊢ Π A F ≡ Π B (F [ rew A B ])
  Π₂ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F
                           → Γ , A ⊢ G
                           → Γ , A ⊢ F ≡ G
     → Γ ⊢ Π A F ≡ Π A G
  E  : {Γ : Ctx}     → Γ ⊢
     → {t u : Trm Γ} → Γ ⊢ t ∷ U
                     → Γ ⊢ u ∷ U
                     → Γ ⊢ t ≡ u ∷ U
     → Γ ⊢ E t ≡ E u

data _⊢_≡_∷_ where
  -- generators
  β : {Γ : Ctx}         → Γ ⊢
    → {A : Typ Γ}       → Γ ⊢ A
    → {F : Typ (Γ , A)} → Γ , A ⊢ F
    → {f : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
    → {B : Typ Γ}       → Γ ⊢ B
    → {t : Trm Γ}       → Γ ⊢ t ∷ B
    → Γ ⊢ A ≡ B
    → Γ ⊢ · A F (ƛ A F f) B t
        ≡ f [ sub t ]
        ∷ F [ sub t ]
  η : {Γ : Ctx}         → Γ ⊢
    → {A : Typ Γ}       → Γ ⊢ A
    → {F : Typ (Γ , A)} → Γ , A ⊢ F
    → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
    → Γ ⊢ f
        ≡ ƛ A F (· (A [ wkn A ]) (F [ wkn A , A ]) (f [ wkn A ]) (A [ wkn A ]) (` (A [ wkn A ]) z))
        ∷ Π A F

  -- reflexive closure
  refl : {Γ : Ctx}   → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {t : Trm Γ} → Γ ⊢ t ∷ A
       → Γ ⊢ t ≡ t ∷ A

  -- transitive closure
  trans : {Γ : Ctx}   → Γ ⊢
        → {A : Typ Γ} → Γ ⊢ A
        → {s : Trm Γ} → Γ ⊢ s ∷ A
        → {t : Trm Γ} → Γ ⊢ t ∷ A
        → {u : Trm Γ} → Γ ⊢ u ∷ A
        → Γ ⊢ s ≡ t ∷ A
        → Γ ⊢ t ≡ u ∷ A
        → Γ ⊢ s ≡ u ∷ A

  -- symmetric closure
  symm : {Γ : Ctx} → Γ ⊢
       → {A : Typ Γ} → Γ ⊢ A
       → {t : Trm Γ} → Γ ⊢ t ∷ A
       → {u : Trm Γ} → Γ ⊢ u ∷ A
       → Γ ⊢ t ≡ u ∷ A
       → Γ ⊢ u ≡ t ∷ A

  -- congruence closure
  conv : {Γ : Ctx}     → Γ ⊢
       → {A B : Typ Γ} → Γ ⊢ A
                       → Γ ⊢ B
                       → Γ ⊢ A ≡ B
       → {t : Trm Γ}   → Γ ⊢ t ∷ A
       → {u : Trm Γ}   → Γ ⊢ u ∷ A
                       → Γ ⊢ t ≡ u ∷ A
       → Γ ⊢ t ≡ u ∷ B

  -- congruence closure: minimal dependent type theory
  ƛ₁ : {Γ : Ctx}         → Γ ⊢
     → {A B : Typ Γ}     → Γ ⊢ A
                         → Γ ⊢ B
                         → Γ ⊢ A ≡ B
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
     → Γ ⊢ ƛ A F f ≡ ƛ B (F [ rew A B ]) (f [ rew A B ]) ∷ Π A F
  ƛ₂ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F
                           → Γ , A ⊢ G
                           → Γ , A ⊢ F ≡ G
     → {f : Trm (Γ , A)}   → Γ , A ⊢ f ∷ F
     → Γ ⊢ ƛ A F f ≡ ƛ A G f ∷ Π A F
  ƛ₃ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F : Typ (Γ , A)}   → Γ , A ⊢ F
     → {f g : Trm (Γ , A)} → Γ , A ⊢ f ∷ F
                           → Γ , A ⊢ g ∷ F
                           → Γ , A ⊢ f ≡ g ∷ F
     → Γ ⊢ ƛ A F f ≡ ƛ A F g ∷ Π A F
  ·₁ : {Γ : Ctx}         → Γ ⊢
     → {A C : Typ Γ}     → Γ ⊢ A
                         → Γ ⊢ C
                         → Γ ⊢ A ≡ C
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
     → {B : Typ Γ}       → Γ ⊢ B
     → {t : Trm Γ}       → Γ ⊢ t ∷ B
     → Γ ⊢ · A F f B t ≡ · C (F [ rew A C ]) f B t ∷ F [ sub t ]
  ·₂ : {Γ : Ctx}           → Γ ⊢
     → {A : Typ Γ}         → Γ ⊢ A
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F
                           → Γ , A ⊢ G
                           → Γ , A ⊢ F ≡ G
     → {f : Trm Γ}         → Γ ⊢ f ∷ Π A F
     → {B : Typ Γ}         → Γ ⊢ B
     → {t : Trm Γ}         → Γ ⊢ t ∷ B
     → Γ ⊢ · A F f B t ≡ · A G f B t ∷ F [ sub t ]
  ·₃ : {Γ : Ctx}         → Γ ⊢
     → {A : Typ Γ}       → Γ ⊢ A
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f g : Trm Γ}     → Γ ⊢ f ∷ Π A F
                         → Γ ⊢ g ∷ Π A F
                         → Γ ⊢ f ≡ g ∷ Π A F
     → {B : Typ Γ}       → Γ ⊢ B
     → {t : Trm Γ}       → Γ ⊢ t ∷ B
     → Γ ⊢ · A F f B t ≡ · A F g B t ∷ F [ sub t ]
  ·₄ : {Γ : Ctx}         → Γ ⊢
     → {A : Typ Γ}       → Γ ⊢ A
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
     → {B D : Typ Γ}     → Γ ⊢ B
                         → Γ ⊢ D
                         → Γ ⊢ B ≡ D
     → {t : Trm Γ}       → Γ ⊢ t ∷ B
     → Γ ⊢ · A F f B t ≡ · A F f D t ∷ F [ sub t ]
  ·₅ : {Γ : Ctx}         → Γ ⊢
     → {A : Typ Γ}       → Γ ⊢ A
     → {F : Typ (Γ , A)} → Γ , A ⊢ F
     → {f : Trm Γ}       → Γ ⊢ f ∷ Π A F
     → {B : Typ Γ}       → Γ ⊢ B
     → {t u : Trm Γ}     → Γ ⊢ t ∷ B
                         → Γ ⊢ u ∷ B
                         → Γ ⊢ t ≡ u ∷ B
     → Γ ⊢ · A F f B t ≡ · A F f B u ∷ F [ sub t ]

data _⊢ where
  [◆] : ◆ ⊢
  [,] : {Γ : Ctx} {A : Typ Γ}
      → Γ ⊢ → Γ ⊢ A
      → Γ , A ⊢

data _⊢_ where
  -- minimal dependent type theory
  [Π] : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)}
      → Γ ⊢ → Γ ⊢ A → Γ , A ⊢ F
      → Γ ⊢ Π A F
  [U] : {Γ : Ctx}
      → Γ ⊢
      → Γ ⊢ U
  [E] : {Γ : Ctx} {t : Trm Γ}
      → Γ ⊢ → Γ ⊢ t ∷ U
      → Γ ⊢ E t

data _⊢_∷_ where
  conv : {Γ : Ctx} {A B : Typ Γ} {t : Trm Γ}
       → Γ ⊢ → Γ ⊢ A → Γ ⊢ B → Γ ⊢ t ∷ A
       → Γ ⊢ A ≡ B
       → Γ ⊢ t ∷ B
  [`] : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
      → Γ ⊢ → Γ ⊢ A
      → Γ ⊢ var-typ v ≡ A
      → Γ ⊢ ` A v ∷ A
      
  -- minimal dependent type theory
  [ƛ] : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm (Γ , A)}
      → Γ ⊢ → Γ ⊢ A → Γ , A ⊢ F → Γ , A ⊢ f ∷ F
      → Γ ⊢ ƛ A F f ∷ Π A F
  [·] : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm Γ} {B : Typ Γ} {t : Trm Γ}
      → Γ ⊢ → Γ ⊢ A → Γ , A ⊢ F → Γ ⊢ f ∷ Π A F → Γ ⊢ B → Γ ⊢ t ∷ B
      → Γ ⊢ A ≡ B
      → Γ ⊢ · A F f B t ∷ F [ sub t ]

data _⊢_∷wkn : (Γ : Ctx) (σ : Wkn Γ) → Set
infix 4 _⊢_∷wkn

data _⊢_∷wkn where
  [wkn] : {Γ : Ctx} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ A
        → Γ ⊢ wkn A ∷wkn
  [,]   : {Γ : Ctx} {σ : Wkn Γ} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ σ ∷wkn → Γ ⊢ A
        → Γ , A ⊢ σ , A ∷wkn

data _⊢_∷sub : (Γ : Ctx) (σ : Sub Γ) → Set
infix 4 _⊢_∷sub

data _⊢_∷sub where
  [sub] : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ}
        → Γ ⊢ → Γ ⊢ A → Γ ⊢ t ∷ A
        → Γ , A ⊢ sub t ∷sub
  [,]   : {Γ : Ctx} {σ : Sub Γ} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ σ ∷sub → Γ ⊢ A
        → Γ , A ⊢ σ , A ∷sub

data _⊢_∷rew : (Γ : Ctx) (σ : Rew Γ) → Set
infix 4 _⊢_∷rew

data _⊢_∷rew where
  [rew] : {Γ : Ctx} {A B : Typ Γ}
        → Γ ⊢ → Γ ⊢ A → Γ ⊢ B → Γ ⊢ B ≡ A
        → Γ , A ⊢ rew A B ∷rew
  [,]   : {Γ : Ctx} {σ : Rew Γ} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ σ ∷rew → Γ ⊢ A
        → Γ , A ⊢ σ , A ∷rew
