
open import Agda.Builtin.Equality

open import OpsNotation
open import HEq
open import Either

open import TT.Syntax
open import TT.Typing
open import TT.HEq
open import TT.Telescope
open import TT.OpsLemmas

module TT.OpsAdmissibility where

wkn-typ-eqv-0 : {Γ : Ctx} {A B : Typ Γ} (A≡B : Γ ⊢ A ≡0T B) (σ : Wkn Γ) → Γ [ σ ] ⊢ A [ σ ] ≡0T B [ σ ]
wkn-trm-eqv-0 : {Γ : Ctx} {t u : Trm Γ} (t≡u : Γ ⊢ t ≡0t u) (σ : Wkn Γ) → Γ [ σ ] ⊢ t [ σ ] ≡0t u [ σ ]
sub-typ-eqv-0 : {Γ : Ctx} {A B : Typ Γ} (A≡B : Γ ⊢ A ≡0T B) (σ : Sub Γ) → Γ [ σ ] ⊢ A [ σ ] ≡0T B [ σ ]
sub-trm-eqv-0 : {Γ : Ctx} {t u : Trm Γ} (t≡u : Γ ⊢ t ≡0t u) (σ : Sub Γ) → Γ [ σ ] ⊢ t [ σ ] ≡0t u [ σ ]

instance
  denote-wkn-typ-eqv-0 : {Γ : Ctx} {A B : Typ Γ} → OpNotation (Γ ⊢ A ≡0T B) (λ _ → Wkn Γ) (λ _ σ → Γ [ σ ] ⊢ A [ σ ] ≡0T B [ σ ])
  _[_] ⦃ denote-wkn-typ-eqv-0 ⦄ = wkn-typ-eqv-0
  denote-wkn-trm-eqv-0 : {Γ : Ctx} {t u : Trm Γ} → OpNotation (Γ ⊢ t ≡0t u) (λ _ → Wkn Γ) (λ _ σ → Γ [ σ ] ⊢ t [ σ ] ≡0t u [ σ ])
  _[_] ⦃ denote-wkn-trm-eqv-0 ⦄ = wkn-trm-eqv-0
  denote-sub-typ-eqv-0 : {Γ : Ctx} {A B : Typ Γ} → OpNotation (Γ ⊢ A ≡0T B) (λ _ → Sub Γ) (λ _ σ → Γ [ σ ] ⊢ A [ σ ] ≡0T B [ σ ])
  _[_] ⦃ denote-sub-typ-eqv-0 ⦄ = sub-typ-eqv-0
  denote-sub-trm-eqv-0 : {Γ : Ctx} {t u : Trm Γ} → OpNotation (Γ ⊢ t ≡0t u) (λ _ → Sub Γ) (λ _ σ → Γ [ σ ] ⊢ t [ σ ] ≡0t u [ σ ])
  _[_] ⦃ denote-sub-trm-eqv-0 ⦄ = sub-trm-eqv-0

wkn-typ-eqv-0 ()
sub-typ-eqv-0 ()

wkn-trm-eqv-0 (β {Γ} {A} {F} {f} {B} {t}) σ
  rewrite ≡-of-≅ (sub-wkn-trm f σ A t 𝟙)
  = β
wkn-trm-eqv-0 (η {Γ} {A} {F} {f})         σ
  rewrite ≡-of-≅ (
    begin
      (·
        (A [ wkn A ] [ σ , A ])
        (F [ wkn A , A ] [ σ , A , A [ wkn A ] ])
        (f [ wkn A ] [ σ , A ])
        (A [ wkn A ] [ σ , A ])
        (` (A [ wkn A ] [ σ , A ]) z))
    ≅⟨ ≅-trm-· refl (nxt-wkn-typ A σ A 𝟙) (nxt-wkn-typ F σ A (𝟙 , A)) (nxt-wkn-trm f σ A 𝟙) (nxt-wkn-typ A σ A 𝟙) (≅-trm-` refl (nxt-wkn-typ A σ A 𝟙) refl) ⟩
      (·
        (A [ σ ] [ wkn (A [ σ ]) ])
        (F [ σ , A ] [ wkn (A [ σ ]) , A [ σ ] ])
        (f [ σ ] [ wkn (A [ σ ]) ])
        (A [ σ ] [ wkn (A [ σ ]) ])
        (` (A [ σ ] [ wkn (A [ σ ]) ]) z))
    ∎)
  = η

sub-trm-eqv-0 (β {Γ} {A} {F} {f} {B} {t}) σ
  rewrite ≡-of-≅ (sub-sub-trm f σ A t 𝟙)
  = β
sub-trm-eqv-0 (η {Γ} {A} {F} {f})         σ
  rewrite ≡-of-≅ (
    begin
      (·
        (A [ wkn A ] [ σ , A ])
        (F [ wkn A , A ] [ σ , A , A [ wkn A ] ])
        (f [ wkn A ] [ σ , A ])
        (A [ wkn A ] [ σ , A ])
        (` (A [ wkn A ] [ σ , A ]) z))
    ≅⟨ ≅-trm-· refl (nxt-sub-typ A σ A 𝟙) (nxt-sub-typ F σ A (𝟙 , A)) (nxt-sub-trm f σ A 𝟙) (nxt-sub-typ A σ A 𝟙) (≅-trm-` refl (nxt-sub-typ A σ A 𝟙) refl) ⟩
      (·
        (A [ σ ] [ wkn (A [ σ ]) ])
        (F [ σ , A ] [ wkn (A [ σ ]) , A [ σ ] ])
        (f [ σ ] [ wkn (A [ σ ]) ])
        (A [ σ ] [ wkn (A [ σ ]) ])
        (` (A [ σ ] [ wkn (A [ σ ]) ]) z))
    ∎)
  = η

wkn-typ-eqv-1 : {Γ : Ctx} {A B : Typ Γ} (A≡B : Γ ⊢ A ≡1T B) (σ : Wkn Γ) → Γ [ σ ] ⊢ A [ σ ] ≡1T B [ σ ]
wkn-trm-eqv-1 : {Γ : Ctx} {t u : Trm Γ} (t≡u : Γ ⊢ t ≡1t u) (σ : Wkn Γ) → Γ [ σ ] ⊢ t [ σ ] ≡1t u [ σ ]
sub-typ-eqv-1 : {Γ : Ctx} {A B : Typ Γ} (A≡B : Γ ⊢ A ≡1T B) (σ : Sub Γ) → Γ [ σ ] ⊢ A [ σ ] ≡1T B [ σ ]
sub-trm-eqv-1 : {Γ : Ctx} {t u : Trm Γ} (t≡u : Γ ⊢ t ≡1t u) (σ : Sub Γ) → Γ [ σ ] ⊢ t [ σ ] ≡1t u [ σ ]

instance
  denote-wkn-typ-eqv-1 : {Γ : Ctx} {A B : Typ Γ} → OpNotation (Γ ⊢ A ≡1T B) (λ _ → Wkn Γ) (λ _ σ → Γ [ σ ] ⊢ A [ σ ] ≡1T B [ σ ])
  _[_] ⦃ denote-wkn-typ-eqv-1 ⦄ = wkn-typ-eqv-1
  denote-wkn-trm-eqv-1 : {Γ : Ctx} {t u : Trm Γ} → OpNotation (Γ ⊢ t ≡1t u) (λ _ → Wkn Γ) (λ _ σ → Γ [ σ ] ⊢ t [ σ ] ≡1t u [ σ ])
  _[_] ⦃ denote-wkn-trm-eqv-1 ⦄ = wkn-trm-eqv-1
  denote-sub-typ-eqv-1 : {Γ : Ctx} {A B : Typ Γ} → OpNotation (Γ ⊢ A ≡1T B) (λ _ → Sub Γ) (λ _ σ → Γ [ σ ] ⊢ A [ σ ] ≡1T B [ σ ])
  _[_] ⦃ denote-sub-typ-eqv-1 ⦄ = sub-typ-eqv-1
  denote-sub-trm-eqv-1 : {Γ : Ctx} {t u : Trm Γ} → OpNotation (Γ ⊢ t ≡1t u) (λ _ → Sub Γ) (λ _ σ → Γ [ σ ] ⊢ t [ σ ] ≡1t u [ σ ])
  _[_] ⦃ denote-sub-trm-eqv-1 ⦄ = sub-trm-eqv-1

wkn-typ-eqv-1 (rew A≡B)  σ = rew (A≡B [ σ ])
wkn-typ-eqv-1 (Π₁ {Γ} {A} {B} A≡B F) σ
  rewrite ≡-of-≅ (rew-wkn-typ F σ A B 𝟙)
  = Π₁ (A≡B [ σ ]) (F [ σ , A ])
wkn-typ-eqv-1 (Π₂ A F≡G) σ = Π₂ (A [ σ ]) (F≡G [ σ , A ])
wkn-typ-eqv-1 (E t≡u)    σ = E (t≡u [ σ ])

sub-typ-eqv-1 (rew A≡B)  σ = rew (A≡B [ σ ])
sub-typ-eqv-1 (Π₁ {Γ} {A} {B} A≡B F) σ
  rewrite ≡-of-≅ (rew-sub-typ F σ A B 𝟙)
  = Π₁ (A≡B [ σ ]) (F [ σ , A ])
sub-typ-eqv-1 (Π₂ A F≡G) σ = Π₂ (A [ σ ]) (F≡G [ σ , A ])
sub-typ-eqv-1 (E t≡u)    σ = E (t≡u [ σ ])

wkn-trm-eqv-1 (rew t≡u)        σ = rew (t≡u [ σ ])
wkn-trm-eqv-1 (ƛ₁ {Γ} {A} {B} A≡B F f)     σ
  rewrite ≡-of-≅ (rew-wkn-typ F σ A B 𝟙)
  rewrite ≡-of-≅ (rew-wkn-trm f σ A B 𝟙)
  = ƛ₁ (A≡B [ σ ]) (F [ σ , A ]) (f [ σ , A ])
wkn-trm-eqv-1 (ƛ₂ A F≡G f)     σ = ƛ₂ (A [ σ ]) (F≡G [ σ , A ]) (f [ σ , A ])
wkn-trm-eqv-1 (ƛ₃ A F f≡g)     σ = ƛ₃ (A [ σ ]) (F [ σ , A ]) (f≡g [ σ , A ])
wkn-trm-eqv-1 (·₁ {Γ} {A} {C} A≡C F f B t) σ
  rewrite ≡-of-≅ (rew-wkn-typ F σ A C 𝟙)
  = ·₁ (A≡C [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])
wkn-trm-eqv-1 (·₂ A F≡G f B t) σ = ·₂ (A [ σ ]) (F≡G [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])
wkn-trm-eqv-1 (·₃ A F f≡g B t) σ = ·₃ (A [ σ ]) (F [ σ , A ]) (f≡g [ σ ]) (B [ σ ]) (t [ σ ])
wkn-trm-eqv-1 (·₄ A F f B≡D t) σ = ·₄ (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B≡D [ σ ]) (t [ σ ])
wkn-trm-eqv-1 (·₅ A F f B t≡u) σ = ·₅ (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t≡u [ σ ])

sub-trm-eqv-1 (rew t≡u)        σ = rew (t≡u [ σ ])
sub-trm-eqv-1 (ƛ₁ {Γ} {A} {B} A≡B F f)     σ
  rewrite ≡-of-≅ (rew-sub-typ F σ A B 𝟙)
  rewrite ≡-of-≅ (rew-sub-trm f σ A B 𝟙)
  = ƛ₁ (A≡B [ σ ]) (F [ σ , A ]) (f [ σ , A ])
sub-trm-eqv-1 (ƛ₂ A F≡G f)     σ = ƛ₂ (A [ σ ]) (F≡G [ σ , A ]) (f [ σ , A ])
sub-trm-eqv-1 (ƛ₃ A F f≡g)     σ = ƛ₃ (A [ σ ]) (F [ σ , A ]) (f≡g [ σ , A ])
sub-trm-eqv-1 (·₁ {Γ} {A} {C} A≡C F f B t) σ
  rewrite ≡-of-≅ (rew-sub-typ F σ A C 𝟙)
  = ·₁ (A≡C [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])
sub-trm-eqv-1 (·₂ A F≡G f B t) σ = ·₂ (A [ σ ]) (F≡G [ σ , A ]) (f [ σ ]) (B [ σ ]) (t [ σ ])
sub-trm-eqv-1 (·₃ A F f≡g B t) σ = ·₃ (A [ σ ]) (F [ σ , A ]) (f≡g [ σ ]) (B [ σ ]) (t [ σ ])
sub-trm-eqv-1 (·₄ A F f B≡D t) σ = ·₄ (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B≡D [ σ ]) (t [ σ ])
sub-trm-eqv-1 (·₅ A F f B t≡u) σ = ·₅ (A [ σ ]) (F [ σ , A ]) (f [ σ ]) (B [ σ ]) (t≡u [ σ ])

wkn-typ-eqv : {Γ : Ctx} {A B : Typ Γ} (A≡B : Γ ⊢ A ≡T B) (σ : Wkn Γ) → Γ [ σ ] ⊢ A [ σ ] ≡T B [ σ ]
wkn-trm-eqv : {Γ : Ctx} {t u : Trm Γ} (t≡u : Γ ⊢ t ≡t u) (σ : Wkn Γ) → Γ [ σ ] ⊢ t [ σ ] ≡t u [ σ ]
sub-typ-eqv : {Γ : Ctx} {A B : Typ Γ} (A≡B : Γ ⊢ A ≡T B) (σ : Sub Γ) → Γ [ σ ] ⊢ A [ σ ] ≡T B [ σ ]
sub-trm-eqv : {Γ : Ctx} {t u : Trm Γ} (t≡u : Γ ⊢ t ≡t u) (σ : Sub Γ) → Γ [ σ ] ⊢ t [ σ ] ≡t u [ σ ]

instance
  denote-wkn-typ-eqv : {Γ : Ctx} {A B : Typ Γ} → OpNotation (Γ ⊢ A ≡T B) (λ _ → Wkn Γ) (λ _ σ → Γ [ σ ] ⊢ A [ σ ] ≡T B [ σ ])
  _[_] ⦃ denote-wkn-typ-eqv ⦄ = wkn-typ-eqv
  denote-wkn-trm-eqv : {Γ : Ctx} {t u : Trm Γ} → OpNotation (Γ ⊢ t ≡t u) (λ _ → Wkn Γ) (λ _ σ → Γ [ σ ] ⊢ t [ σ ] ≡t u [ σ ])
  _[_] ⦃ denote-wkn-trm-eqv ⦄ = wkn-trm-eqv
  denote-sub-typ-eqv : {Γ : Ctx} {A B : Typ Γ} → OpNotation (Γ ⊢ A ≡T B) (λ _ → Sub Γ) (λ _ σ → Γ [ σ ] ⊢ A [ σ ] ≡T B [ σ ])
  _[_] ⦃ denote-sub-typ-eqv ⦄ = sub-typ-eqv
  denote-sub-trm-eqv : {Γ : Ctx} {t u : Trm Γ} → OpNotation (Γ ⊢ t ≡t u) (λ _ → Sub Γ) (λ _ σ → Γ [ σ ] ⊢ t [ σ ] ≡t u [ σ ])
  _[_] ⦃ denote-sub-trm-eqv ⦄ = sub-trm-eqv

wkn-typ-eqv (rew→ A≡B)      σ = rew→ (A≡B [ σ ])
wkn-typ-eqv (rew← A≡B)      σ = rew← (A≡B [ σ ])
wkn-typ-eqv refl            σ = refl
wkn-typ-eqv (trans A≡B B≡C) σ = trans (A≡B [ σ ]) (B≡C [ σ ])

sub-typ-eqv (rew→ A≡B)      σ = rew→ (A≡B [ σ ])
sub-typ-eqv (rew← A≡B)      σ = rew← (A≡B [ σ ])
sub-typ-eqv refl            σ = refl
sub-typ-eqv (trans A≡B B≡C) σ = trans (A≡B [ σ ]) (B≡C [ σ ])

wkn-trm-eqv (rew→ A≡B)      σ = rew→ (A≡B [ σ ])
wkn-trm-eqv (rew← A≡B)      σ = rew← (A≡B [ σ ])
wkn-trm-eqv refl            σ = refl
wkn-trm-eqv (trans A≡B B≡C) σ = trans (A≡B [ σ ]) (B≡C [ σ ])

sub-trm-eqv (rew→ A≡B)      σ = rew→ (A≡B [ σ ])
sub-trm-eqv (rew← A≡B)      σ = rew← (A≡B [ σ ])
sub-trm-eqv refl            σ = refl
sub-trm-eqv (trans A≡B B≡C) σ = trans (A≡B [ σ ]) (B≡C [ σ ])

wkn-var-typ : {Γ : Ctx} (v : Var Γ) (σ : Wkn Γ) → var-typ v [ σ ] ≅ var-typ (v [ σ ])
wkn-var-typ v     (wkn A) = refl
wkn-var-typ z     (σ , A) = nxt-wkn-typ A σ A 𝟙
wkn-var-typ (s v) (σ , A) =
  begin
    var-typ v [ wkn A ] [ σ , A ]
  ≅⟨ nxt-wkn-typ _ _ _ 𝟙 ⟩
    var-typ v [ σ ] [ wkn (A [ σ ]) ]
  ≅⟨ ≅-wkn-typ refl (wkn-var-typ v σ) refl ⟩
    var-typ (v [ σ ]) [ wkn (A [ σ ]) ]
  ∎

wkn-ctx-typing : {Γ : Ctx} {σ : Wkn Γ} → Γ ⊢ → Γ ⊢ σ ∷wkn → Γ [ σ ] ⊢
wkn-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Wkn Γ} → Γ ⊢ A → Γ ⊢ σ ∷wkn → Γ [ σ ] ⊢ A [ σ ]
wkn-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Wkn Γ} → Γ ⊢ t ∷ A → Γ ⊢ σ ∷wkn → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ]

instance
  denote-wkn-ctx-typing : {Γ : Ctx} {σ : Wkn Γ} → OpNotation (Γ ⊢) (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Γ [ σ ] ⊢)
  _[_] ⦃ denote-wkn-ctx-typing ⦄ = wkn-ctx-typing
  denote-wkn-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Wkn Γ} → OpNotation (Γ ⊢ A) (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Γ [ σ ] ⊢ A [ σ ])
  _[_] ⦃ denote-wkn-typ-typing ⦄ = wkn-typ-typing
  denote-wkn-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Wkn Γ} → OpNotation (Γ ⊢ t ∷ A) (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-wkn-trm-typing ⦄ = wkn-trm-typing

wkn-ctx-typing Γ⊢           ([wkn] _ Γ⊢A)       = [,] Γ⊢ Γ⊢A
wkn-ctx-typing ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷wkn _) = [,] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ])

wkn-typ-typing ([Π] Γ⊢ Γ⊢A Γ,A⊢F) Γ⊢σ∷wkn = [Π] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ])
wkn-typ-typing ([U] Γ⊢)           Γ⊢σ∷wkn = [U] (Γ⊢ [ Γ⊢σ∷wkn ])
wkn-typ-typing ([E] Γ⊢ Γ⊢t∷U)     Γ⊢σ∷wkn = [E] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢t∷U [ Γ⊢σ∷wkn ])

wkn-trm-typing {σ = σ} (conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B) Γ⊢σ∷wkn = conv (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ⊢B [ Γ⊢σ∷wkn ]) (Γ⊢t∷A [ Γ⊢σ∷wkn ]) (Γ⊢A≡B [ σ ])
wkn-trm-typing {σ = σ} ([`] {Γ} {A} {v} Γ⊢ Γ⊢A Γ⊢typv≡A) Γ⊢σ∷wkn = [`] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) p
  where p : Γ [ σ ] ⊢ var-typ (v [ σ ]) ≡T A [ σ ]
        p rewrite ≡-of-≅ (≅-symm (wkn-var-typ v σ)) = Γ⊢typv≡A [ σ ]
wkn-trm-typing ([ƛ] Γ⊢ Γ⊢A Γ,A⊢F Γ,A⊢f∷F) Γ⊢σ∷wkn = [ƛ] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ]) (Γ,A⊢f∷F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ])
wkn-trm-typing {_} {_} {_} {σ} ([·] {Γ} {A} {F} {f} {B} {t} Γ⊢ Γ⊢A Γ,A⊢F Γ⊢f∷ΠAF Γ⊢B Γ⊢t∷B Γ⊢A≡B) Γ⊢σ∷wkn
  rewrite ≡-of-≅ (sub-wkn-typ F σ A t 𝟙)
  = [·] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ] ) (Γ⊢f∷ΠAF [ Γ⊢σ∷wkn ]) (Γ⊢B [ Γ⊢σ∷wkn ]) (Γ⊢t∷B [ Γ⊢σ∷wkn ]) (Γ⊢A≡B [ σ ])

data Var⊕Trm-Typing {Γ : Ctx} (A : Typ Γ) : (x : Var Γ ⊕ Trm Γ) → Set where
  inl : {v : Var Γ} → var-typ v ≡ A → Var⊕Trm-Typing A (inl v)
  inr : {t : Trm Γ} → Γ ⊢ t ∷ A     → Var⊕Trm-Typing A (inr t)

wkn-var⊕trm-typing : {Γ : Ctx} {A : Typ Γ} {x : Var Γ ⊕ Trm Γ} {σ : Wkn Γ} (Γ⊢x∷A : Var⊕Trm-Typing A x) (Γ⊢σ∷wkn : Γ ⊢ σ ∷wkn) → Var⊕Trm-Typing (A [ σ ]) (x [ σ ])
wkn-var⊕trm-typing {Γ} {A} {_} {σ} (inl {v} refl) Γ⊢σ∷wkn = inl (≡-of-≅ (≅-symm (wkn-var-typ v σ)))
wkn-var⊕trm-typing (inr Γ⊢t∷A)  Γ⊢σ∷wkn = inr (Γ⊢t∷A [ Γ⊢σ∷wkn ])

instance
  denote-wkn-var⊕trm-typing : {Γ : Ctx} {A : Typ Γ} {x : Var Γ ⊕ Trm Γ} {σ : Wkn Γ} → OpNotation (Var⊕Trm-Typing A x) (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Var⊕Trm-Typing (A [ σ ]) (x [ σ ]))
  _[_] ⦃ denote-wkn-var⊕trm-typing ⦄ = wkn-var⊕trm-typing

var-typ-typing : {Γ : Ctx} (v : Var Γ) → Γ ⊢ → Γ ⊢ var-typ v
var-typ-typing z     ([,] Γ⊢ Γ⊢A) = Γ⊢A [ [wkn] Γ⊢ Γ⊢A ]
var-typ-typing (s v) ([,] Γ⊢ Γ⊢A) = var-typ-typing v Γ⊢ [ [wkn] Γ⊢ Γ⊢A ]

var-typ-typing-sub : {Γ : Ctx} (v : Var Γ) (σ : Sub Γ) → Γ ⊢ → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ → Γ [ σ ] ⊢ var-typ v [ σ ]
var-typ-typing-sub z     (sub {Γ} {A} t) ([,] Γ⊢ Γ⊢A) ([sub] _ _ Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ A A t 𝟙)
  = Γ⊢A
var-typ-typing-sub (s v) (sub {Γ} {A} t) ([,] Γ⊢ Γ⊢A) ([sub] _ _ Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ (var-typ v) A t 𝟙)
  = var-typ-typing v Γ⊢
var-typ-typing-sub z     (_,_ {Γ} σ A)   ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷sub _) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ A σ A 𝟙)
  = Γσ⊢Aσ [ [wkn] Γσ⊢ Γσ⊢Aσ ]
var-typ-typing-sub (s v) (_,_ {Γ} σ A)   ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷sub _) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ (var-typ v) σ A 𝟙)
  = var-typ-typing-sub v σ Γ⊢ Γ⊢σ∷sub Γσ⊢ [ [wkn] Γσ⊢ Γσ⊢Aσ ]

sub-var-typing : {Γ : Ctx} (v : Var Γ) (σ : Sub Γ) → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ → Var⊕Trm-Typing (var-typ v [ σ ]) (v [ σ ])
sub-var-typing  z         (sub {Γ} {A} t) ([sub] Γ⊢ Γ⊢A Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ A A t 𝟙)
  = inr Γ⊢t∷A
sub-var-typing  (s v)     (sub {Γ} {A} t) ([sub] Γ⊢ Γ⊢A Γ⊢t∷A) _
  rewrite ≡-of-≅ (wkn-sub-typ (var-typ v) A t 𝟙)
  = inl refl
sub-var-typing  z         (_,_ {Γ} σ A)   ([,]   Γ⊢ Γ⊢σ∷sub Γ⊢A) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ A σ A 𝟙)
  = inl refl
sub-var-typing  (s {Γ} v) (σ , A)         ([,]   Γ⊢ Γ⊢σ∷sub Γ⊢A) ([,] Γσ⊢ Γσ⊢Aσ)
  rewrite ≡-of-≅ (nxt-sub-typ (var-typ v) σ A 𝟙)
  = sub-var-typing v σ Γ⊢σ∷sub Γσ⊢ [ [wkn] Γσ⊢ Γσ⊢Aσ ]

trm-of-var⊕trm-typing : {Γ : Ctx} {A B : Typ Γ} {x : Var Γ ⊕ Trm Γ} → Γ ⊢ → Γ ⊢ A → Γ ⊢ B → Var⊕Trm-Typing A x → Γ ⊢ A ≡T B → Γ ⊢ trm-of-var⊕trm B x ∷ B
trm-of-var⊕trm-typing Γ⊢ Γ⊢A Γ⊢B (inl refl) Γ⊢A≡B = [`] Γ⊢ Γ⊢B Γ⊢A≡B
trm-of-var⊕trm-typing Γ⊢ Γ⊢A Γ⊢B (inr Γ⊢t∷A)  Γ⊢A≡B = conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B

sub-ctx-typing : {Γ : Ctx} {σ : Sub Γ} → Γ ⊢ → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢
sub-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Sub Γ} → Γ ⊢ A → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ A [ σ ]
sub-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Sub Γ} → Γ ⊢ t ∷ A → Γ ⊢ σ ∷sub → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ]

instance
  denote-sub-ctx-typing : {Γ : Ctx} {σ : Sub Γ} → OpNotation (Γ ⊢) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢)
  _[_] ⦃ denote-sub-ctx-typing ⦄ = sub-ctx-typing
  denote-sub-typ-typing : {Γ : Ctx} {A : Typ Γ} {σ : Sub Γ} → OpNotation (Γ ⊢ A) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢ A [ σ ])
  _[_] ⦃ denote-sub-typ-typing ⦄ = sub-typ-typing
  denote-sub-trm-typing : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ} {σ : Sub Γ} → OpNotation (Γ ⊢ t ∷ A) (λ _ → Γ ⊢ σ ∷sub) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-sub-trm-typing ⦄ = sub-trm-typing

sub-ctx-typing ([,] Γ⊢ Γ⊢A) ([sub] _ _ Γ⊢t∷A)   = Γ⊢
sub-ctx-typing ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷sub _) = [,] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ])

sub-typ-typing ([Π] Γ⊢ Γ⊢A Γ,A⊢F) Γ⊢σ∷sub = [Π] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ])
sub-typ-typing ([U] Γ⊢)           Γ⊢σ∷sub = [U] (Γ⊢ [ Γ⊢σ∷sub ])
sub-typ-typing ([E] Γ⊢ Γ⊢t∷U)     Γ⊢σ∷sub = [E] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢t∷U [ Γ⊢σ∷sub ])

sub-trm-typing {σ = σ} (conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B) Γ⊢σ∷sub = conv (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ⊢B [ Γ⊢σ∷sub ]) (Γ⊢t∷A [ Γ⊢σ∷sub ]) (Γ⊢A≡B [ σ ])
sub-trm-typing {σ = σ} ([`] {Γ} {A} {v} Γ⊢ Γ⊢A Γ⊢typv≡A) Γ⊢σ∷sub = trm-of-var⊕trm-typing (Γ⊢ [ Γ⊢σ∷sub ]) (var-typ-typing-sub v σ Γ⊢ Γ⊢σ∷sub (Γ⊢ [ Γ⊢σ∷sub ])) (Γ⊢A [ Γ⊢σ∷sub ]) (sub-var-typing v σ Γ⊢σ∷sub (Γ⊢ [ Γ⊢σ∷sub ])) (Γ⊢typv≡A [ σ ])
sub-trm-typing ([ƛ] Γ⊢ Γ⊢A Γ,A⊢F Γ,A⊢f∷F) Γ⊢σ∷sub = [ƛ] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ]) (Γ,A⊢f∷F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ])
sub-trm-typing {_} {_} {_} {σ} ([·] {Γ} {A} {F} {f} {B} {t} Γ⊢ Γ⊢A Γ,A⊢F Γ⊢f∷ΠAF Γ⊢B Γ⊢t∷B Γ⊢A≡B) Γ⊢σ∷sub
  rewrite ≡-of-≅ (sub-sub-typ F σ A t 𝟙)
  = [·] (Γ⊢ [ Γ⊢σ∷sub ]) (Γ⊢A [ Γ⊢σ∷sub ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷sub Γ⊢A ] ) (Γ⊢f∷ΠAF [ Γ⊢σ∷sub ]) (Γ⊢B [ Γ⊢σ∷sub ]) (Γ⊢t∷B [ Γ⊢σ∷sub ]) (Γ⊢A≡B [ σ ])
