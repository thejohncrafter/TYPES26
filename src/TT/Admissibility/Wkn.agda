
open import OpsNotation
open import HEq
open import Either

open import TT.Syntax
open import TT.Typing
open import TT.HEq
open import TT.Telescope
open import TT.OpsLemmas
open import TT.HeqLemmas

module TT.Admissibility.Wkn where

wkn-typ-eqv : {Γ : Ctx} {A B : Typ Γ}             {σ : Wkn Γ} (A≡B : Γ ⊢ A ≡ B)     (⊢σ∷ : Γ ⊢ σ ∷wkn) → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ]
wkn-trm-eqv : {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Wkn Γ} (t≡u : Γ ⊢ t ≡ u ∷ A) (⊢σ∷ : Γ ⊢ σ ∷wkn) → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ]

instance
  denote-wkn-typ-eqv : {Γ : Ctx} {A B : Typ Γ}             {σ : Wkn Γ} → OpNotation (Γ ⊢ A ≡ B)     (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Γ [ σ ] ⊢ A [ σ ] ≡ B [ σ ])
  _[_] ⦃ denote-wkn-typ-eqv ⦄ = wkn-typ-eqv
  denote-wkn-trm-eqv : {Γ : Ctx} {t u : Trm Γ} {A : Typ Γ} {σ : Wkn Γ} → OpNotation (Γ ⊢ t ≡ u ∷ A) (λ _ → Γ ⊢ σ ∷wkn) (λ _ _ → Γ [ σ ] ⊢ t [ σ ] ≡ u [ σ ] ∷ A [ σ ])
  _[_] ⦃ denote-wkn-trm-eqv ⦄ = wkn-trm-eqv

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

wkn-typ-eqv (refl Γ⊢ ⊢A)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ])
wkn-typ-eqv (trans Γ⊢ ⊢A ⊢B ⊢C A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
wkn-typ-eqv (symm Γ⊢ ⊢A ⊢B A≡B)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

wkn-typ-eqv {σ = σ} (Π₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F) ⊢σ∷
  rewrite ≡-of-≅ (rew-wkn-typ F σ A B 𝟙)
  = Π₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-typ-eqv {σ = σ} (Π₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G) ⊢σ∷
  = Π₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-typ-eqv {σ = σ} (E Γ⊢ t∷ u∷ t≡u) ⊢σ∷ = E (Γ⊢ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

wkn-trm-eqv {σ = σ} (β {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷ {B} ⊢B {t} t∷ A≡B) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (sub-wkn-trm f σ A t 𝟙))
      (≅-symm (sub-wkn-typ F σ A t 𝟙))
      (β (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]))
wkn-trm-eqv {σ = σ} (η {Γ} Γ⊢ {A} ⊢A {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl refl (≅-trm-·
        refl
        (nxt-wkn-typ A σ A 𝟙)
        (nxt-wkn-typ F σ A (𝟙 , A))
        (nxt-wkn-trm f σ A 𝟙)
        (nxt-wkn-typ A σ A 𝟙)
        (≅-trm-` refl (nxt-wkn-typ A σ A 𝟙) refl))))
      refl
      (η (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ [,] Γ⊢ ⊢σ∷ ⊢A ]) (f∷ [ ⊢σ∷ ]))

wkn-trm-eqv (refl Γ⊢ ⊢A t∷)                ⊢σ∷ = refl (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ])
wkn-trm-eqv (trans Γ⊢ ⊢A s∷ t∷ u∷ A≡B B≡C) ⊢σ∷ = trans (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (s∷ [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (B≡C [ ⊢σ∷ ])
wkn-trm-eqv (symm Γ⊢ ⊢A t∷ u∷ t≡u)         ⊢σ∷ = symm (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ])

wkn-trm-eqv (conv Γ⊢ ⊢A ⊢B t∷A u∷A t≡u A≡B) ⊢σ∷ = conv (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷A [ ⊢σ∷ ]) (u∷A [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ])

wkn-trm-eqv {σ = σ} (ƛ₁ {Γ} Γ⊢ {A} {B} ⊢A ⊢B A≡B {F} ⊢F {f} f∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-ƛ refl refl (rew-wkn-typ F σ A B 𝟙) (rew-wkn-trm f σ A B 𝟙)))
      refl
      (ƛ₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (A≡B [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-trm-eqv {σ = σ} (ƛ₂ {Γ} Γ⊢ {A} ⊢A ⊢F ⊢G F≡G f∷) ⊢σ∷
  = ƛ₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-trm-eqv {σ = σ} (ƛ₃ {Γ} Γ⊢ {A} ⊢A ⊢F f∷ g∷ f≡g) ⊢σ∷
  = ƛ₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ↑∷ ]) (g∷ [ ⊢σ↑∷ ]) (f≡g [ ⊢σ↑∷ ])
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

wkn-trm-eqv {σ = σ} (·₁ {Γ} Γ⊢ {A} {C} ⊢A ⊢C A≡C {F} ⊢F f∷ ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      (≅-symm (≅-trm-· refl refl (rew-wkn-typ F σ A C 𝟙) refl refl refl))
      (≅-symm (sub-wkn-typ F σ _ t 𝟙))
      (·₁ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢C [ ⊢σ∷ ]) (A≡C [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-trm-eqv {σ = σ} (·₂ {Γ} Γ⊢ {A} ⊢A {F} ⊢F ⊢G F≡G f∷ ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-wkn-typ F σ _ t 𝟙))
      (·₂ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (⊢G [ ⊢σ↑∷ ]) (F≡G [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-trm-eqv {σ = σ} (·₃ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ g∷ f≡g ⊢B {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-wkn-typ F σ _ t 𝟙))
      (·₃ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (g∷ [ ⊢σ∷ ]) (f≡g [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-trm-eqv {σ = σ} (·₄ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ ⊢B ⊢D B≡D {t} t∷) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-wkn-typ F σ _ t 𝟙))
      (·₄ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (⊢D [ ⊢σ∷ ]) (B≡D [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A
wkn-trm-eqv {σ = σ} (·₅ {Γ} Γ⊢ {A} ⊢A {F} ⊢F f∷ ⊢B {t} t∷ u∷ t≡u) ⊢σ∷
  = cast-trm-eqv
      refl
      refl
      (≅-symm (sub-wkn-typ F σ _ t 𝟙))
      (·₅ (Γ⊢ [ ⊢σ∷ ]) (⊢A [ ⊢σ∷ ]) (⊢F [ ⊢σ↑∷ ]) (f∷ [ ⊢σ∷ ]) (⊢B [ ⊢σ∷ ]) (t∷ [ ⊢σ∷ ]) (u∷ [ ⊢σ∷ ]) (t≡u [ ⊢σ∷ ]))
  where ⊢σ↑∷ : Γ , A ⊢ σ , _ ∷wkn
        ⊢σ↑∷ = [,] Γ⊢ ⊢σ∷ ⊢A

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

wkn-ctx-typing Γ⊢           ([wkn] _ Γ⊢A)       = [,] Γ⊢ Γ⊢A
wkn-ctx-typing ([,] Γ⊢ Γ⊢A) ([,]   _ Γ⊢σ∷wkn _) = [,] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ])

wkn-typ-typing ([Π] Γ⊢ Γ⊢A Γ,A⊢F) Γ⊢σ∷wkn = [Π] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ])
wkn-typ-typing ([U] Γ⊢)           Γ⊢σ∷wkn = [U] (Γ⊢ [ Γ⊢σ∷wkn ])
wkn-typ-typing ([E] Γ⊢ Γ⊢t∷U)     Γ⊢σ∷wkn = [E] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢t∷U [ Γ⊢σ∷wkn ])

wkn-trm-typing {σ = σ} (conv Γ⊢ Γ⊢A Γ⊢B Γ⊢t∷A Γ⊢A≡B) Γ⊢σ∷wkn = conv (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ⊢B [ Γ⊢σ∷wkn ]) (Γ⊢t∷A [ Γ⊢σ∷wkn ]) (Γ⊢A≡B [ Γ⊢σ∷wkn ])
wkn-trm-typing {σ = σ} ([`] {Γ} {A} {v} Γ⊢ Γ⊢A Γ⊢typv≡A) Γ⊢σ∷wkn = [`] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) p
  where p : Γ [ σ ] ⊢ var-typ (v [ σ ]) ≡ A [ σ ]
        p rewrite ≡-of-≅ (≅-symm (wkn-var-typ v σ)) = Γ⊢typv≡A [ Γ⊢σ∷wkn ]
wkn-trm-typing ([ƛ] Γ⊢ Γ⊢A Γ,A⊢F Γ,A⊢f∷F) Γ⊢σ∷wkn = [ƛ] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ]) (Γ,A⊢f∷F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ])
wkn-trm-typing {_} {_} {_} {σ} ([·] {Γ} {A} {F} {f} {B} {t} Γ⊢ Γ⊢A Γ,A⊢F Γ⊢f∷ΠAF Γ⊢B Γ⊢t∷B Γ⊢A≡B) Γ⊢σ∷wkn
  rewrite ≡-of-≅ (sub-wkn-typ F σ A t 𝟙)
  = [·] (Γ⊢ [ Γ⊢σ∷wkn ]) (Γ⊢A [ Γ⊢σ∷wkn ]) (Γ,A⊢F [ [,] Γ⊢ Γ⊢σ∷wkn Γ⊢A ] ) (Γ⊢f∷ΠAF [ Γ⊢σ∷wkn ]) (Γ⊢B [ Γ⊢σ∷wkn ]) (Γ⊢t∷B [ Γ⊢σ∷wkn ]) (Γ⊢A≡B [ Γ⊢σ∷wkn ])

var-typ-typing : {Γ : Ctx} (v : Var Γ) → Γ ⊢ → Γ ⊢ var-typ v
var-typ-typing z     ([,] Γ⊢ Γ⊢A) = Γ⊢A [ [wkn] Γ⊢ Γ⊢A ]
var-typ-typing (s v) ([,] Γ⊢ Γ⊢A) = var-typ-typing v Γ⊢ [ [wkn] Γ⊢ Γ⊢A ]
