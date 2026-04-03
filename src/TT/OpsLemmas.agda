
open import OpsNotation
open import HEq
open import Either

open import TT.Syntax
open import TT.HEq
open import TT.Telescope

module TT.OpsLemmas where

wkn-trm-of-var⊕trm
  : {Γ : Ctx} (A : Typ Γ) (x : Var Γ ⊕ Trm Γ) (σ : Wkn Γ)
  → trm-of-var⊕trm A x [ σ ] ≅ trm-of-var⊕trm (A [ σ ]) (x [ σ ])
wkn-trm-of-var⊕trm A (inl v) σ = refl
wkn-trm-of-var⊕trm A (inr t) σ = refl

sub-trm-of-var⊕trm
  : {Γ : Ctx} (A : Typ Γ) (x : Var Γ ⊕ Trm Γ) (σ : Sub Γ)
  → trm-of-var⊕trm A x [ σ ] ≅ trm-of-var⊕trm (A [ σ ]) (x [ σ ])
sub-trm-of-var⊕trm A (inl v) σ = refl
sub-trm-of-var⊕trm A (inr t) σ = refl

rew-trm-of-var⊕trm
  : {Γ : Ctx} (A : Typ Γ) (x : Var Γ ⊕ Trm Γ) (σ : Rew Γ)
  → trm-of-var⊕trm A x [ σ ] ≅ trm-of-var⊕trm (A [ σ ]) (x [ σ ])
rew-trm-of-var⊕trm A (inl v) σ = refl
rew-trm-of-var⊕trm A (inr t) σ = refl

nxt-wkn-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ Δ [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-wkn-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ v [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-wkn-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ A [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-wkn-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ t [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-wkn-ctx ◆ σ T 𝟙 = refl
nxt-wkn-ctx (Γ , A) σ T 𝟙 = refl
nxt-wkn-ctx (Γ , A) σ T (te , A) = ≅-ctx-, (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te)

nxt-wkn-var (z {Γ} {A})   σ T 𝟙        = refl
nxt-wkn-var (z {Γ} {A})   σ T (te , A) = ≅-var-z (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te)
nxt-wkn-var (s {Γ} {A} v) σ T 𝟙        = refl
nxt-wkn-var (s {Γ} {A} v) σ T (te , A) = ≅-var-s (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te) (nxt-wkn-var v σ T te)

nxt-wkn-typ (Π {Γ} A F) σ T te = ≅-typ-Π (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te) (nxt-wkn-typ F σ T (te , A))
nxt-wkn-typ (U {Γ})     σ T te = ≅-typ-U (nxt-wkn-ctx Γ σ T te)
nxt-wkn-typ (E {Γ} t)   σ T te = ≅-typ-E (nxt-wkn-ctx Γ σ T te) (nxt-wkn-trm t σ T te)

nxt-wkn-trm (` {Γ} A v)       σ T te = ≅-trm-` (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te) (nxt-wkn-var v σ T te)
nxt-wkn-trm (ƛ {Γ} A F f)     σ T te = ≅-trm-ƛ (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te) (nxt-wkn-typ F σ T (te , A)) (nxt-wkn-trm f σ T (te , A))
nxt-wkn-trm (· {Γ} A F f B t) σ T te = ≅-trm-· (nxt-wkn-ctx Γ σ T te) (nxt-wkn-typ A σ T te) (nxt-wkn-typ F σ T (te , A)) (nxt-wkn-trm f σ T te) (nxt-wkn-typ B σ T te) (nxt-wkn-trm t σ T te)

nxt-wkn-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ x [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-wkn-var⊕trm {Γ} (inl v) σ T te = ≅-var⊕trm-inl (nxt-wkn-ctx Γ σ T te) (nxt-wkn-var v σ T te)
nxt-wkn-var⊕trm {Γ} (inr t) σ T te = ≅-var⊕trm-inr (nxt-wkn-ctx Γ σ T te) (nxt-wkn-trm t σ T te)

nxt-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ Δ [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ v [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ A [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ t [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-sub-ctx ◆ σ T 𝟙 = refl
nxt-sub-ctx (Γ , A) σ T 𝟙 = refl
nxt-sub-ctx (Γ , A) σ T (te , A) = ≅-ctx-, (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te)

nxt-sub-var (z {Γ} {A})   σ T 𝟙        = refl
nxt-sub-var (z {Γ} {A})   σ T (te , A) = ≅-var⊕trm-inl (≅-ctx-, (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te)) (≅-var-z (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te))
nxt-sub-var (s {Γ} {A} v) σ T 𝟙        = refl
nxt-sub-var (s {Γ} {A} v) σ T (te , A) =
  begin
    v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T) ] [ wkn (A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T) ]) ]
  ≅⟨ ≅-wkn-var⊕trm (nxt-sub-ctx Γ σ T te) (nxt-sub-var v σ T te) (≅-wkn-wkn (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te)) ⟩
    v [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ] [ wkn (A [ tele te σ ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]) ]
  ≅⟨ ≅-symm (nxt-wkn-var⊕trm _ _ _ 𝟙) ⟩
    v [ tele te σ ] [ wkn (A [ tele te σ ]) ] [ tele (te [ σ ]) (wkn (T [ σ ])) , A [ tele te σ ] ]
  ∎

nxt-sub-typ (Π {Γ} A F) σ T te = ≅-typ-Π (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te) (nxt-sub-typ F σ T (te , A))
nxt-sub-typ (U {Γ})     σ T te = ≅-typ-U (nxt-sub-ctx Γ σ T te)
nxt-sub-typ (E {Γ} t)   σ T te = ≅-typ-E (nxt-sub-ctx Γ σ T te) (nxt-sub-trm t σ T te)

nxt-sub-trm (` {Γ} A v)       σ T te =
  begin
    trm-of-var⊕trm
      (A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T) ])
      (v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T) ])
  ≅⟨ ≅-trm-of-var⊕trm (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te) (nxt-sub-var v σ T te) ⟩
    trm-of-var⊕trm
      (A [ tele te σ ] [ tele (te [ σ ]) (wkn (T [ σ ])) ])
      (v [ tele te σ ] [ tele (te [ σ ]) (wkn (T [ σ ])) ])
  ≅⟨ ≅-symm (wkn-trm-of-var⊕trm (A [ tele te σ ]) (v [ tele te σ ]) _) ⟩
    trm-of-var⊕trm (A [ tele te σ ]) (v [ tele te σ ]) [ tele (te [ σ ]) (wkn (T [ σ ])) ]
  ∎
nxt-sub-trm (ƛ {Γ} A F f)     σ T te = ≅-trm-ƛ (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te) (nxt-sub-typ F σ T (te , A)) (nxt-sub-trm f σ T (te , A))
nxt-sub-trm (· {Γ} A F f B t) σ T te = ≅-trm-· (nxt-sub-ctx Γ σ T te) (nxt-sub-typ A σ T te) (nxt-sub-typ F σ T (te , A)) (nxt-sub-trm f σ T te) (nxt-sub-typ B σ T te) (nxt-sub-trm t σ T te)

nxt-sub-var⊕trm
  : {Δ : Ctx} → (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ x [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-sub-var⊕trm {Γ} (inl v) σ T te = nxt-sub-var v σ T te
nxt-sub-var⊕trm {Γ} (inr t) σ T te = ≅-var⊕trm-inr (nxt-sub-ctx Γ σ T te) (nxt-sub-trm t σ T te)

nxt-rew-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ Δ [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-rew-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ v [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-rew-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ A [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-rew-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ t [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]

nxt-rew-ctx ◆ σ T 𝟙 = refl
nxt-rew-ctx (Γ , A) σ T 𝟙 = refl
nxt-rew-ctx (Γ , A) σ T (te , A) = ≅-ctx-, (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te)

nxt-rew-var (z {Γ} {A})   σ T 𝟙        = refl
nxt-rew-var (z {Γ} {A})   σ T (te , A) = ≅-var-z (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te)
nxt-rew-var (s {Γ} {A} v) σ T 𝟙        = refl
nxt-rew-var (s {Γ} {A} v) σ T (te , A) = ≅-var-s (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te) (nxt-rew-var v σ T te)

nxt-rew-typ (Π {Γ} A F) σ T te = ≅-typ-Π (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te) (nxt-rew-typ F σ T (te , A))
nxt-rew-typ (U {Γ})     σ T te = ≅-typ-U (nxt-rew-ctx Γ σ T te)
nxt-rew-typ (E {Γ} t)   σ T te = ≅-typ-E (nxt-rew-ctx Γ σ T te) (nxt-rew-trm t σ T te)

nxt-rew-trm (` {Γ} A v)       σ T te = ≅-trm-` (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te) (nxt-rew-var v σ T te)
nxt-rew-trm (ƛ {Γ} A F f)     σ T te = ≅-trm-ƛ (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te) (nxt-rew-typ F σ T (te , A)) (nxt-rew-trm f σ T (te , A))
nxt-rew-trm (· {Γ} A F f B t) σ T te = ≅-trm-· (nxt-rew-ctx Γ σ T te) (nxt-rew-typ A σ T te) (nxt-rew-typ F σ T (te , A)) (nxt-rew-trm f σ T te) (nxt-rew-typ B σ T te) (nxt-rew-trm t σ T te)

nxt-rew-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ x [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-rew-var⊕trm {Γ} (inl v) σ T te = ≅-var⊕trm-inl (nxt-rew-ctx Γ σ T te) (nxt-rew-var v σ T te)
nxt-rew-var⊕trm {Γ} (inr t) σ T te = ≅-var⊕trm-inr (nxt-rew-ctx Γ σ T te) (nxt-rew-trm t σ T te)

wkn-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ Δ

wkn-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ inl {Var Δ} {Trm Δ} v

wkn-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ A

wkn-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ t

wkn-sub-ctx ◆       T u 𝟙        = refl
wkn-sub-ctx (Γ , A) T u 𝟙        = refl
wkn-sub-ctx (Γ , A) T u (te , A) = ≅-ctx-, (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te)

wkn-sub-var (z {Γ} {A})   T u 𝟙        = refl
wkn-sub-var (z {Γ} {A})   T u (te , A) = ≅-var⊕trm-inl (≅-ctx-, (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te)) (≅-var-z (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te))
wkn-sub-var (s {Γ} {A} v) T u 𝟙        = refl
wkn-sub-var (s {Γ} {A} v) T u (te , A) =
  begin
    v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ] [ wkn (A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]) ]
  ≅⟨ ≅-wkn-var⊕trm (wkn-sub-ctx Γ T u te) (wkn-sub-var v T u te) (≅-wkn-wkn (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te)) ⟩
    inl v                                                 [ wkn A ]
  ∎

wkn-sub-typ (Π {Γ} A F) T u te = ≅-typ-Π (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te) (wkn-sub-typ F T u (te , A))
wkn-sub-typ (U {Γ})     T u te = ≅-typ-U (wkn-sub-ctx Γ T u te)
wkn-sub-typ (E {Γ} t)   T u te = ≅-typ-E (wkn-sub-ctx Γ T u te) (wkn-sub-trm t T u te)

wkn-sub-trm (` {Γ} A v)       T u te =
  begin
    trm-of-var⊕trm
      (A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ])
      (v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ])
  ≅⟨ ≅-trm-of-var⊕trm (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te) (wkn-sub-var v T u te) ⟩
    ` A v
  ∎
wkn-sub-trm (ƛ {Γ} A F f)     T u te = ≅-trm-ƛ (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te) (wkn-sub-typ F T u (te , A)) (wkn-sub-trm f T u (te , A))
wkn-sub-trm (· {Γ} A F f B t) T u te = ≅-trm-· (wkn-sub-ctx Γ T u te) (wkn-sub-typ A T u te) (wkn-sub-typ F T u (te , A)) (wkn-sub-trm f T u te) (wkn-sub-typ B T u te) (wkn-sub-trm t T u te)

wkn-sub-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ x
wkn-sub-var⊕trm {Γ} (inl v) T u te = wkn-sub-var v T u te
wkn-sub-var⊕trm {Γ} (inr t) T u te = ≅-var⊕trm-inr (wkn-sub-ctx Γ T u te) (wkn-sub-trm t T u te)

sub-wkn-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ Δ [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-wkn-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-wkn-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-wkn-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ t [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-wkn-ctx (Γ , A) σ T u 𝟙        = refl
sub-wkn-ctx (Γ , A) σ T u (te , A) = ≅-ctx-, (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te)

sub-wkn-var (z {Γ} {A})   σ T u 𝟙        = refl
sub-wkn-var (z {Γ} {A})   σ T u (te , A) = ≅-var⊕trm-inl (≅-ctx-, (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te)) (≅-var-z (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te))
sub-wkn-var (s {Γ} {A} v) σ T u 𝟙        = refl
sub-wkn-var (s {Γ} {A} v) σ T u (te , A) =
  begin
    v [ tele te (sub u) ] [ wkn (A [ tele te (sub u) ])         ] [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
  ≅⟨ nxt-wkn-var⊕trm (v [ tele te (sub u) ]) (tele (te [ sub u ]) σ) (A [ tele te (sub u) ]) 𝟙 ⟩
    v [ tele te (sub u) ] [ tele (te [ sub u ]) σ               ] [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
  ≅⟨ ≅-wkn-var⊕trm (sub-wkn-ctx Γ σ T u te) (sub-wkn-var v σ T u te) (≅-wkn-wkn (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te)) ⟩
    v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ] [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
  ∎

sub-wkn-typ (Π {Γ} A F) σ T u te = ≅-typ-Π (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te) (sub-wkn-typ F σ T u (te , A))
sub-wkn-typ (U {Γ})     σ T u te = ≅-typ-U (sub-wkn-ctx Γ σ T u te)
sub-wkn-typ (E {Γ} t)   σ T u te = ≅-typ-E (sub-wkn-ctx Γ σ T u te) (sub-wkn-trm t σ T u te)

sub-wkn-trm (` {Γ} A v)       σ T u te =
  begin
    trm-of-var⊕trm (A [ tele te (sub u) ]) (v [ tele te (sub u) ]) [ tele (te [ sub u ]) σ ]
  ≅⟨ wkn-trm-of-var⊕trm (A [ tele te (sub u) ]) (v [ tele te (sub u) ]) _ ⟩
    trm-of-var⊕trm
      (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ])
      (v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ])
  ≅⟨ ≅-trm-of-var⊕trm (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te) (sub-wkn-var v σ T u te) ⟩
    trm-of-var⊕trm
      (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ])
      (v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ])
  ∎
sub-wkn-trm (ƛ {Γ} A F f)     σ T u te = ≅-trm-ƛ (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te) (sub-wkn-typ F σ T u (te , A)) (sub-wkn-trm f σ T u (te , A))
sub-wkn-trm (· {Γ} A F f B t) σ T u te = ≅-trm-· (sub-wkn-ctx Γ σ T u te) (sub-wkn-typ A σ T u te) (sub-wkn-typ F σ T u (te , A)) (sub-wkn-trm f σ T u te) (sub-wkn-typ B σ T u te) (sub-wkn-trm t σ T u te)

sub-wkn-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ x [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-wkn-var⊕trm {Γ} (inl v) σ T u te = sub-wkn-var v σ T u te
sub-wkn-var⊕trm {Γ} (inr t) σ T u te = ≅-var⊕trm-inr (sub-wkn-ctx Γ σ T u te) (sub-wkn-trm t σ T u te)

sub-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ Δ [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ t [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-sub-ctx (Γ , A) σ T u 𝟙        = refl
sub-sub-ctx (Γ , A) σ T u (te , A) = ≅-ctx-, (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te)

sub-sub-var (z {Γ} {A})   σ T u 𝟙        = refl
sub-sub-var (z {Γ} {A})   σ T u (te , A) = ≅-var⊕trm-inl (≅-ctx-, (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te)) (≅-var-z (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te))
sub-sub-var (s {Γ} {A} v) σ T u 𝟙        = ≅-symm (wkn-sub-var⊕trm _ _ _ 𝟙)
sub-sub-var (s {Γ} {A} v) σ T u (te , A) =
  begin
    v [ tele te (sub u) ] [ wkn (A [ tele te (sub u) ])         ] [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
  ≅⟨ nxt-sub-var⊕trm (v [ tele te (sub u) ]) _ _ 𝟙 ⟩
    v [ tele te (sub u) ] [ tele (te [ sub u ]) σ               ] [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
  ≅⟨ ≅-wkn-var⊕trm (sub-sub-ctx Γ σ T u te) (sub-sub-var v σ T u te) (≅-wkn-wkn (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te)) ⟩
    v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ] [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
  ≅⟨ ≅-symm (nxt-sub-var⊕trm (v [ tele te (σ , T) ]) _ _ 𝟙) ⟩
    v [ tele te (σ , T) ] [ wkn (A [ tele te (σ , T) ])         ] [ tele (te [ σ , T ]) (sub (u [ σ ])) , A [ tele te (σ , T) ] ]
  ∎

sub-sub-typ (Π {Γ} A F) σ T u te = ≅-typ-Π (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te) (sub-sub-typ F σ T u (te , A))
sub-sub-typ (U {Γ})     σ T u te = ≅-typ-U (sub-sub-ctx Γ σ T u te)
sub-sub-typ (E {Γ} t)   σ T u te = ≅-typ-E (sub-sub-ctx Γ σ T u te) (sub-sub-trm t σ T u te)

sub-sub-trm (` {Γ} A v)       σ T u te =
  begin
    trm-of-var⊕trm (A [ tele te (sub u) ]) (v [ tele te (sub u) ]) [ tele (te [ sub u ]) σ ]
  ≅⟨ sub-trm-of-var⊕trm (A [ tele te (sub u) ]) (v [ tele te (sub u) ]) _ ⟩
    trm-of-var⊕trm
      (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ])
      (v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ])
  ≅⟨ ≅-trm-of-var⊕trm (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te) (sub-sub-var v σ T u te) ⟩
    trm-of-var⊕trm
      (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ])
      (v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ])
  ≅⟨ ≅-symm (sub-trm-of-var⊕trm (A [ tele te (σ , T) ]) (v [ tele te (σ , T) ]) _) ⟩
    trm-of-var⊕trm (A [ tele te (σ , T) ]) (v [ tele te (σ , T) ]) [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
  ∎
sub-sub-trm (ƛ {Γ} A F f)     σ T u te = ≅-trm-ƛ (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te) (sub-sub-typ F σ T u (te , A)) (sub-sub-trm f σ T u (te , A))
sub-sub-trm (· {Γ} A F f B t) σ T u te = ≅-trm-· (sub-sub-ctx Γ σ T u te) (sub-sub-typ A σ T u te) (sub-sub-typ F σ T u (te , A)) (sub-sub-trm f σ T u te) (sub-sub-typ B σ T u te) (sub-sub-trm t σ T u te)

sub-sub-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ x [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-sub-var⊕trm {Γ} (inl v) σ T u te = sub-sub-var v σ T u te
sub-sub-var⊕trm {Γ} (inr t) σ T u te = ≅-var⊕trm-inr (sub-sub-ctx Γ σ T u te) (sub-sub-trm t σ T u te)

sub-rew-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ Δ [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-rew-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-rew-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-rew-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ t [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]

sub-rew-ctx (Γ , A) σ T u 𝟙        = refl
sub-rew-ctx (Γ , A) σ T u (te , A) = ≅-ctx-, (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te)

sub-rew-var (z {Γ} {A})   σ T u 𝟙        = refl
sub-rew-var (z {Γ} {A})   σ T u (te , A) = ≅-var⊕trm-inl (≅-ctx-, (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te)) (≅-var-z (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te))
sub-rew-var (s {Γ} {A} v) σ T u 𝟙        = refl
sub-rew-var (s {Γ} {A} v) σ T u (te , A) =
  begin
    v [ tele te (sub u) ] [ wkn (A [ tele te (sub u) ])         ] [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
  ≅⟨ nxt-rew-var⊕trm (v [ tele te (sub u) ]) (tele (te [ sub u ]) σ) (A [ tele te (sub u) ]) 𝟙 ⟩
    v [ tele te (sub u) ] [ tele (te [ sub u ]) σ               ] [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
  ≅⟨ ≅-wkn-var⊕trm (sub-rew-ctx Γ σ T u te) (sub-rew-var v σ T u te) (≅-wkn-wkn (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te)) ⟩
    v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ] [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
  ∎

sub-rew-typ (Π {Γ} A F) σ T u te = ≅-typ-Π (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te) (sub-rew-typ F σ T u (te , A))
sub-rew-typ (U {Γ})     σ T u te = ≅-typ-U (sub-rew-ctx Γ σ T u te)
sub-rew-typ (E {Γ} t)   σ T u te = ≅-typ-E (sub-rew-ctx Γ σ T u te) (sub-rew-trm t σ T u te)

sub-rew-trm (` {Γ} A v)       σ T u te =
  begin
    trm-of-var⊕trm (A [ tele te (sub u) ]) (v [ tele te (sub u) ]) [ tele (te [ sub u ]) σ ]
  ≅⟨ rew-trm-of-var⊕trm (A [ tele te (sub u) ]) (v [ tele te (sub u) ]) _ ⟩
    trm-of-var⊕trm
      (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ])
      (v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ])
  ≅⟨ ≅-trm-of-var⊕trm (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te) (sub-rew-var v σ T u te) ⟩
    trm-of-var⊕trm
      (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ])
      (v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ])
  ∎
sub-rew-trm (ƛ {Γ} A F f)     σ T u te = ≅-trm-ƛ (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te) (sub-rew-typ F σ T u (te , A)) (sub-rew-trm f σ T u (te , A))
sub-rew-trm (· {Γ} A F f B t) σ T u te = ≅-trm-· (sub-rew-ctx Γ σ T u te) (sub-rew-typ A σ T u te) (sub-rew-typ F σ T u (te , A)) (sub-rew-trm f σ T u te) (sub-rew-typ B σ T u te) (sub-rew-trm t σ T u te)

sub-rew-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ x [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-rew-var⊕trm {Γ} (inl v) σ T u te = sub-rew-var v σ T u te
sub-rew-var⊕trm {Γ} (inr t) σ T u te = ≅-var⊕trm-inr (sub-rew-ctx Γ σ T u te) (sub-rew-trm t σ T u te)

wkn-rew-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ Δ [ tele te (wkn T₂) ]

wkn-rew-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ v [ tele te (wkn T₂) ]

wkn-rew-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ A [ tele te (wkn T₂) ]

wkn-rew-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ t [ tele te (wkn T₂) ]

wkn-rew-ctx Γ       T₁ T₂ 𝟙        = refl
wkn-rew-ctx (Γ , A) T₁ T₂ (te , A) = ≅-ctx-, (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te)

wkn-rew-var (z {Γ} {A})   T₁ T₂ 𝟙        = refl
wkn-rew-var (z {Γ} {A})   T₁ T₂ (te , A) = ≅-var-z (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te)
wkn-rew-var (s {Γ} {A} v) T₁ T₂ 𝟙        = refl
wkn-rew-var (s {Γ} {A} v) T₁ T₂ (te , A) = ≅-var-s (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te) (wkn-rew-var v T₁ T₂ te)

wkn-rew-typ (Π {Γ} A F) T₁ T₂ te = ≅-typ-Π (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te) (wkn-rew-typ F T₁ T₂ (te , A))
wkn-rew-typ (U {Γ})     T₁ T₂ te = ≅-typ-U (wkn-rew-ctx Γ T₁ T₂ te)
wkn-rew-typ (E {Γ} t)   T₁ T₂ te = ≅-typ-E (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-trm t T₁ T₂ te)

wkn-rew-trm (` {Γ} A v)       T₁ T₂ te = ≅-trm-` (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te) (wkn-rew-var v T₁ T₂ te)
wkn-rew-trm (ƛ {Γ} A F f)     T₁ T₂ te = ≅-trm-ƛ (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te) (wkn-rew-typ F T₁ T₂ (te , A)) (wkn-rew-trm f T₁ T₂ (te , A))
wkn-rew-trm (· {Γ} A F f B t) T₁ T₂ te = ≅-trm-· (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-typ A T₁ T₂ te) (wkn-rew-typ F T₁ T₂ (te , A)) (wkn-rew-trm f T₁ T₂ te) (wkn-rew-typ B T₁ T₂ te) (wkn-rew-trm t T₁ T₂ te)

wkn-rew-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ x [ tele te (wkn T₂) ]
wkn-rew-var⊕trm {Γ} (inl v) T₁ T₂ te = ≅-var⊕trm-inl (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-var v T₁ T₂ te)
wkn-rew-var⊕trm {Γ} (inr t) T₁ T₂ te = ≅-var⊕trm-inr (wkn-rew-ctx Γ T₁ T₂ te) (wkn-rew-trm t T₁ T₂ te)

rew-wkn-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Wkn Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ Δ [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-wkn-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ v [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-wkn-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ A [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-wkn-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ t [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-wkn-ctx (Γ , T₁) σ T₁ T₂ 𝟙        = refl
rew-wkn-ctx (Γ , A ) σ T₁ T₂ (te , A) = ≅-ctx-, (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te)

rew-wkn-var (z {Γ} {A})   σ T₁ T₂ 𝟙        = refl
rew-wkn-var (z {Γ} {A})   σ T₁ T₂ (te , A) = ≅-var-z (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te)
rew-wkn-var (s {Γ} {A} v) σ T₁ T₂ 𝟙        = refl
rew-wkn-var (s {Γ} {A} v) σ T₁ T₂ (te , A) = ≅-var-s (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te) (rew-wkn-var v σ T₁ T₂ te)

rew-wkn-typ (Π {Γ} A F) σ T₁ T₂ te = ≅-typ-Π (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te) (rew-wkn-typ F σ T₁ T₂ (te , A))
rew-wkn-typ (U {Γ})     σ T₁ T₂ te = ≅-typ-U (rew-wkn-ctx Γ σ T₁ T₂ te)
rew-wkn-typ (E {Γ} t)   σ T₁ T₂ te = ≅-typ-E (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-trm t σ T₁ T₂ te)

rew-wkn-trm (` {Γ} A v)       σ T₁ T₂ te = ≅-trm-` (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te) (rew-wkn-var v σ T₁ T₂ te)
rew-wkn-trm (ƛ {Γ} A F f)     σ T₁ T₂ te = ≅-trm-ƛ (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te) (rew-wkn-typ F σ T₁ T₂ (te , A)) (rew-wkn-trm f σ T₁ T₂ (te , A))
rew-wkn-trm (· {Γ} A F f B t) σ T₁ T₂ te = ≅-trm-· (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-typ A σ T₁ T₂ te) (rew-wkn-typ F σ T₁ T₂ (te , A)) (rew-wkn-trm f σ T₁ T₂ te) (rew-wkn-typ B σ T₁ T₂ te) (rew-wkn-trm t σ T₁ T₂ te)

rew-wkn-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Wkn Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → x [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ x [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-wkn-var⊕trm {Γ} (inl v) σ T₁ T₂ te = ≅-var⊕trm-inl (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-var v σ T₁ T₂ te)
rew-wkn-var⊕trm {Γ} (inr t) σ T₁ T₂ te = ≅-var⊕trm-inr (rew-wkn-ctx Γ σ T₁ T₂ te) (rew-wkn-trm t σ T₁ T₂ te)

rew-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ Δ [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ v [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ A [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ t [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-sub-ctx (Γ , T₁) σ T₁ T₂ 𝟙        = refl
rew-sub-ctx (Γ , A ) σ T₁ T₂ (te , A) = ≅-ctx-, (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te)

rew-sub-var (z {Γ} {A})   σ T₁ T₂ 𝟙        = refl
rew-sub-var (z {Γ} {A})   σ T₁ T₂ (te , A) = ≅-var⊕trm-inl (≅-ctx-, (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te)) (≅-var-z (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te))
rew-sub-var (s {Γ} {A} v) σ T₁ T₂ 𝟙
  rewrite ≡-of-≅ (wkn-rew-var⊕trm (v [ σ ]) (A [ σ ]) (T₂ [ σ ]) 𝟙)
  = refl
rew-sub-var (s {Γ} {A} v) σ T₁ T₂ (te , A) =
  begin
    v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂)                 ] [ wkn (A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]) ]
  ≅⟨ ≅-wkn-var⊕trm (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-var v σ T₁ T₂ te) (≅-wkn-wkn (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te)) ⟩
    v [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ] [ wkn (A [ tele te (σ , T₁) ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]) ]
  ≅⟨ ≅-symm (nxt-rew-var⊕trm _ _ _ 𝟙) ⟩
    v [ tele te (σ , T₁)    ] [ wkn (A [ tele te (σ , T₁) ])                     ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) , A [ tele te (σ , T₁) ] ]
  ∎

rew-sub-typ (Π {Γ} A F) σ T₁ T₂ te = ≅-typ-Π (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te) (rew-sub-typ F σ T₁ T₂ (te , A))
rew-sub-typ (U {Γ})     σ T₁ T₂ te = ≅-typ-U (rew-sub-ctx Γ σ T₁ T₂ te)
rew-sub-typ (E {Γ} t)   σ T₁ T₂ te = ≅-typ-E (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-trm t σ T₁ T₂ te)

rew-sub-trm (` {Γ} A v)       σ T₁ T₂ te =
  begin
    trm-of-var⊕trm
      (A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ])
      (v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ])
  ≅⟨ ≅-trm-of-var⊕trm (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te) (rew-sub-var v σ T₁ T₂ te) ⟩
    trm-of-var⊕trm
      (A [ tele te (σ , T₁) ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ])
      (v [ tele te (σ , T₁) ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ])
  ≅⟨ ≅-symm (rew-trm-of-var⊕trm (A [ tele te (σ , T₁) ]) (v [ tele te (σ , T₁) ]) _) ⟩
    trm-of-var⊕trm
      (A [ tele te (σ , T₁) ])
      (v [ tele te (σ , T₁) ])
    [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
  ∎
rew-sub-trm (ƛ {Γ} A F f)     σ T₁ T₂ te = ≅-trm-ƛ (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te) (rew-sub-typ F σ T₁ T₂ (te , A)) (rew-sub-trm f σ T₁ T₂ (te , A))
rew-sub-trm (· {Γ} A F f B t) σ T₁ T₂ te = ≅-trm-· (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-typ A σ T₁ T₂ te) (rew-sub-typ F σ T₁ T₂ (te , A)) (rew-sub-trm f σ T₁ T₂ te) (rew-sub-typ B σ T₁ T₂ te) (rew-sub-trm t σ T₁ T₂ te)

rew-sub-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → x [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ x [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-sub-var⊕trm {Γ} (inl v) σ T₁ T₂ te = rew-sub-var v σ T₁ T₂ te
rew-sub-var⊕trm {Γ} (inr t) σ T₁ T₂ te = ≅-var⊕trm-inr (rew-sub-ctx Γ σ T₁ T₂ te) (rew-sub-trm t σ T₁ T₂ te)

rew-rew-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Rew Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ Δ [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-rew-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ v [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-rew-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ A [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-rew-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ t [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]

rew-rew-ctx (Γ , T₁) σ T₁ T₂ 𝟙        = refl
rew-rew-ctx (Γ , A ) σ T₁ T₂ (te , A) = ≅-ctx-, (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te)

rew-rew-var (z {Γ} {A})   σ T₁ T₂ 𝟙        = refl
rew-rew-var (z {Γ} {A})   σ T₁ T₂ (te , A) = ≅-var-z (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te)
rew-rew-var (s {Γ} {A} v) σ T₁ T₂ 𝟙        = refl
rew-rew-var (s {Γ} {A} v) σ T₁ T₂ (te , A) = ≅-var-s (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te) (rew-rew-var v σ T₁ T₂ te)

rew-rew-typ (Π {Γ} A F) σ T₁ T₂ te = ≅-typ-Π (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te) (rew-rew-typ F σ T₁ T₂ (te , A))
rew-rew-typ (U {Γ})     σ T₁ T₂ te = ≅-typ-U (rew-rew-ctx Γ σ T₁ T₂ te)
rew-rew-typ (E {Γ} t)   σ T₁ T₂ te = ≅-typ-E (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-trm t σ T₁ T₂ te)

rew-rew-trm (` {Γ} A v)       σ T₁ T₂ te = ≅-trm-` (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te) (rew-rew-var v σ T₁ T₂ te)
rew-rew-trm (ƛ {Γ} A F f)     σ T₁ T₂ te = ≅-trm-ƛ (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te) (rew-rew-typ F σ T₁ T₂ (te , A)) (rew-rew-trm f σ T₁ T₂ (te , A))
rew-rew-trm (· {Γ} A F f B t) σ T₁ T₂ te = ≅-trm-· (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-typ A σ T₁ T₂ te) (rew-rew-typ F σ T₁ T₂ (te , A)) (rew-rew-trm f σ T₁ T₂ te) (rew-rew-typ B σ T₁ T₂ te) (rew-rew-trm t σ T₁ T₂ te)

rew-rew-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (σ : Rew Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → x [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ x [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-rew-var⊕trm {Γ} (inl v) σ T₁ T₂ te = ≅-var⊕trm-inl (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-var v σ T₁ T₂ te)
rew-rew-var⊕trm {Γ} (inr t) σ T₁ T₂ te = ≅-var⊕trm-inr (rew-rew-ctx Γ σ T₁ T₂ te) (rew-rew-trm t σ T₁ T₂ te)

rew-id-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ tele te (rew T T) ]
  ≅ Δ

rew-id-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ tele te (rew T T) ]
  ≅ v

rew-id-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ tele te (rew T T) ]
  ≅ A

rew-id-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ tele te (rew T T) ]
  ≅ t

rew-id-ctx (Γ , T₁) T 𝟙        = refl
rew-id-ctx (Γ , A ) T (te , A) = ≅-ctx-, (rew-id-ctx Γ T te) (rew-id-typ A T te)

rew-id-var (z {Γ} {A})   T 𝟙        = refl
rew-id-var (z {Γ} {A})   T (te , A) = ≅-var-z (rew-id-ctx Γ T te) (rew-id-typ A T te)
rew-id-var (s {Γ} {A} v) T 𝟙        = refl
rew-id-var (s {Γ} {A} v) T (te , A) = ≅-var-s (rew-id-ctx Γ T te) (rew-id-typ A T te) (rew-id-var v T te)

rew-id-typ (Π {Γ} A F) T te = ≅-typ-Π (rew-id-ctx Γ T te) (rew-id-typ A T te) (rew-id-typ F T (te , A))
rew-id-typ (U {Γ})     T te = ≅-typ-U (rew-id-ctx Γ T te)
rew-id-typ (E {Γ} t)   T te = ≅-typ-E (rew-id-ctx Γ T te) (rew-id-trm t T te)

rew-id-trm (` {Γ} A v)       T te = ≅-trm-` (rew-id-ctx Γ T te) (rew-id-typ A T te) (rew-id-var v T te)
rew-id-trm (ƛ {Γ} A F f)     T te = ≅-trm-ƛ (rew-id-ctx Γ T te) (rew-id-typ A T te) (rew-id-typ F T (te , A)) (rew-id-trm f T (te , A))
rew-id-trm (· {Γ} A F f B t) T te = ≅-trm-· (rew-id-ctx Γ T te) (rew-id-typ A T te) (rew-id-typ F T (te , A)) (rew-id-trm f T te) (rew-id-typ B T te) (rew-id-trm t T te)

rew-id-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ tele te (rew T T) ]
  ≅ x
rew-id-var⊕trm {Γ} (inl v) T te = ≅-var⊕trm-inl (rew-id-ctx Γ T te) (rew-id-var v T te)
rew-id-var⊕trm {Γ} (inr t) T te = ≅-var⊕trm-inr (rew-id-ctx Γ T te) (rew-id-trm t T te)

rew-comp-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ Δ [ tele te (rew T₁ T₃) ]

rew-comp-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ v [ tele te (rew T₁ T₃) ]

rew-comp-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ A [ tele te (rew T₁ T₃) ]

rew-comp-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ t [ tele te (rew T₁ T₃) ]

rew-comp-ctx (Γ , T₁) T₁ T₂ T₃ 𝟙        = refl
rew-comp-ctx (Γ , A ) T₁ T₂ T₃ (te , A) = ≅-ctx-, (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te)

rew-comp-var (z {Γ} {A})   T₁ T₂ T₃ 𝟙        = refl
rew-comp-var (z {Γ} {A})   T₁ T₂ T₃ (te , A) = ≅-var-z (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te)
rew-comp-var (s {Γ} {A} v) T₁ T₂ T₃ 𝟙        = refl
rew-comp-var (s {Γ} {A} v) T₁ T₂ T₃ (te , A) = ≅-var-s (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te) (rew-comp-var v T₁ T₂ T₃ te)

rew-comp-typ (Π {Γ} A F) T₁ T₂ T₃ te = ≅-typ-Π (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te) (rew-comp-typ F T₁ T₂ T₃ (te , A))
rew-comp-typ (U {Γ})     T₁ T₂ T₃ te = ≅-typ-U (rew-comp-ctx Γ T₁ T₂ T₃ te)
rew-comp-typ (E {Γ} t)   T₁ T₂ T₃ te = ≅-typ-E (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-trm t T₁ T₂ T₃ te)

rew-comp-trm (` {Γ} A v)       T₁ T₂ T₃ te = ≅-trm-` (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te) (rew-comp-var v T₁ T₂ T₃ te)
rew-comp-trm (ƛ {Γ} A F f)     T₁ T₂ T₃ te = ≅-trm-ƛ (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te) (rew-comp-typ F T₁ T₂ T₃ (te , A)) (rew-comp-trm f T₁ T₂ T₃ (te , A))
rew-comp-trm (· {Γ} A F f B t) T₁ T₂ T₃ te = ≅-trm-· (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-typ A T₁ T₂ T₃ te) (rew-comp-typ F T₁ T₂ T₃ (te , A)) (rew-comp-trm f T₁ T₂ T₃ te) (rew-comp-typ B T₁ T₂ T₃ te) (rew-comp-trm t T₁ T₂ T₃ te)

rew-comp-var⊕trm
  : {Δ : Ctx} (x : Var Δ ⊕ Trm Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → x [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ x [ tele te (rew T₁ T₃) ]
rew-comp-var⊕trm {Γ} (inl v) T₁ T₂ T₃ te = ≅-var⊕trm-inl (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-var v T₁ T₂ T₃ te)
rew-comp-var⊕trm {Γ} (inr t) T₁ T₂ T₃ te = ≅-var⊕trm-inr (rew-comp-ctx Γ T₁ T₂ T₃ te) (rew-comp-trm t T₁ T₂ T₃ te)
