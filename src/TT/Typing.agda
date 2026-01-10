
open import OpsNotation

open import TT.Syntax

module TT.Typing where

data _⊢_≡0T_ : (Γ : Ctx) (A B : Typ Γ) → Set
infix 4 _⊢_≡0T_
data _⊢_≡0T_ where

data _⊢_≡0t_ : (Γ : Ctx) (t u : Trm Γ) → Set
infix 4 _⊢_≡0t_
data _⊢_≡0t_ where
  β : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm (Γ , A)} {B : Typ Γ} {t : Trm Γ}
    → Γ ⊢ · A F (ƛ A F f) B t ≡0t f [ sub t ]
  η : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm Γ}
    → Γ ⊢ f ≡0t ƛ A F (· (A [ wkn A ]) (F [ wkn A , A ]) (f [ wkn A ]) (A [ wkn A ]) (` (A [ wkn A ]) z))

data _⊢_≡1T_ : (Γ : Ctx) (A B : Typ Γ) → Set
data _⊢_≡1t_ : (Γ : Ctx) (t u : Trm Γ) → Set
data _⊢_≡T_ : (Γ : Ctx) (A B : Typ Γ) → Set
data _⊢_≡t_ : (Γ : Ctx) (t u : Trm Γ) → Set

infix 4 _⊢_≡1T_
infix 4 _⊢_≡1t_
infix 4 _⊢_≡T_
infix 4 _⊢_≡t_

data _⊢_≡1T_ where
  rew : {Γ : Ctx} {A B : Typ Γ} → Γ ⊢ A ≡0T B → Γ ⊢ A ≡1T B
  Π₁ : {Γ : Ctx}
     → {A B : Typ Γ} → Γ ⊢ A ≡1T B
     → (F : Typ (Γ , A))
     → Γ ⊢ Π A F ≡1T Π B (F [ rew A B ])
  Π₂ : {Γ : Ctx}
     → (A : Typ Γ)
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F ≡1T G
     → Γ ⊢ Π A F ≡1T Π A G
  E  : {Γ : Ctx}
     → {t u : Trm Γ} → Γ ⊢ t ≡1t u
     → Γ ⊢ E t ≡1T E u

data _⊢_≡1t_ where
  rew : {Γ : Ctx} {t u : Trm Γ} → Γ ⊢ t ≡0t u → Γ ⊢ t ≡1t u
  ƛ₁ : {Γ : Ctx}
     → {A B : Typ Γ} → Γ ⊢ A ≡1T B
     → (F : Typ (Γ , A))
     → (f : Trm (Γ , A))
     → Γ ⊢ ƛ A F f ≡1t ƛ B (F [ rew A B ]) (f [ rew A B ])
  ƛ₂ : {Γ : Ctx}
     → (A : Typ Γ)
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F ≡1T G
     → (f : Trm (Γ , A))
     → Γ ⊢ ƛ A F f ≡1t ƛ A G f
  ƛ₃ : {Γ : Ctx}
     → (A : Typ Γ)
     → (F : Typ (Γ , A))
     → {f g : Trm (Γ , A)} → Γ , A ⊢ f ≡1t g
     → Γ ⊢ ƛ A F f ≡1t ƛ A F g
  ·₁ : {Γ : Ctx}
     → {A C : Typ Γ} → Γ ⊢ A ≡1T C
     → (F : Typ (Γ , A))
     → (f : Trm Γ)
     → (B : Typ Γ)
     → (t : Trm Γ)
     → Γ ⊢ · A F f B t ≡1t · C (F [ rew A C ]) f B t
  ·₂ : {Γ : Ctx}
     → (A : Typ Γ)
     → {F G : Typ (Γ , A)} → Γ , A ⊢ F ≡1T G
     → (f : Trm Γ)
     → (B : Typ Γ)
     → (t : Trm Γ)
     → Γ ⊢ · A F f B t ≡1t · A G f B t
  ·₃ : {Γ : Ctx}
     → (A : Typ Γ)
     → (F : Typ (Γ , A))
     → {f g : Trm Γ} → Γ ⊢ f ≡1t g
     → (B : Typ Γ)
     → (t : Trm Γ)
     → Γ ⊢ · A F f B t ≡1t · A F g B t
  ·₄ : {Γ : Ctx}
     → (A : Typ Γ)
     → (F : Typ (Γ , A))
     → (f : Trm Γ)
     → {B D : Typ Γ} → Γ ⊢ B ≡1T D
     → (t : Trm Γ)
     → Γ ⊢ · A F f B t ≡1t · A F f D t
  ·₅ : {Γ : Ctx}
     → (A : Typ Γ)
     → (F : Typ (Γ , A))
     → (f : Trm Γ)
     → (B : Typ Γ)
     → {t u : Trm Γ} → Γ ⊢ t ≡1t u
     → Γ ⊢ · A F f B t ≡1t · A F f B u

data _⊢_≡T_ where
  rew→ : {Γ : Ctx}
      → {A B : Typ Γ} → Γ ⊢ A ≡1T B
      → Γ ⊢ A ≡T B
  rew← : {Γ : Ctx}
      → {A B : Typ Γ} → Γ ⊢ A ≡1T B
      → Γ ⊢ B ≡T A
  refl : {Γ : Ctx} {A : Typ Γ}
       → Γ ⊢ A ≡T A
  trans : {Γ : Ctx} {A B C : Typ Γ}
        → Γ ⊢ A ≡T B
        → Γ ⊢ B ≡T C
        → Γ ⊢ A ≡T C

data _⊢_≡t_ where
  rew→ : {Γ : Ctx}
      → {t u : Trm Γ} → Γ ⊢ t ≡1t u
      → Γ ⊢ t ≡t u
  rew← : {Γ : Ctx}
      → {t u : Trm Γ} → Γ ⊢ t ≡1t u
      → Γ ⊢ t ≡t u
  refl : {Γ : Ctx} {t : Trm Γ}
       → Γ ⊢ t ≡t t
  trans : {Γ : Ctx} {s t u : Trm Γ}
        → Γ ⊢ s ≡t t
        → Γ ⊢ t ≡t u
        → Γ ⊢ s ≡t u

data _⊢ : (Γ : Ctx) → Set
data _⊢_ : (Γ : Ctx) (A : Typ Γ) → Set
data _⊢_∷_ : (Γ : Ctx) (t : Trm Γ) (A : Typ Γ) → Set

infix 4 _⊢
infix 4 _⊢_
infix 4 _⊢_∷_

data _⊢ where
  [◆] : ◆ ⊢
  [,] : {Γ : Ctx} {A : Typ Γ}
      → Γ ⊢ → Γ ⊢ A
      → Γ , A ⊢

data _⊢_ where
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
       → Γ ⊢ A ≡T B
       → Γ ⊢ t ∷ B
  [`] : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
      → Γ ⊢ → Γ ⊢ A
      → Γ ⊢ var-typ v ≡T A
      → Γ ⊢ ` A v ∷ A
  [ƛ] : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm (Γ , A)}
      → Γ ⊢ → Γ ⊢ A → Γ , A ⊢ F → Γ , A ⊢ f ∷ F
      → Γ ⊢ ƛ A F f ∷ Π A F
  [·] : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm Γ} {B : Typ Γ} {t : Trm Γ}
      → Γ ⊢ → Γ ⊢ A → Γ , A ⊢ F → Γ ⊢ f ∷ Π A F → Γ ⊢ B → Γ ⊢ t ∷ B
      → Γ ⊢ A ≡T B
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
        → Γ ⊢ → Γ ⊢ A → Γ ⊢ B → Γ ⊢ A ≡T B
        → Γ , A ⊢ rew A B ∷rew
  [,]   : {Γ : Ctx} {σ : Rew Γ} {A : Typ Γ}
        → Γ ⊢ → Γ ⊢ σ ∷rew → Γ ⊢ A
        → Γ , A ⊢ σ , A ∷rew
