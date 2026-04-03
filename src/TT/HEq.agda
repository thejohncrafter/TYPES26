
open import OpsNotation
open import HEq
open import Either

open import TT.Syntax

module TT.HEq where

≅-var⊕trm-inl
  : {Γ : Ctx} {v : Var Γ}
  → {Δ : Ctx} {w : Var Δ}
  → Γ ≅ Δ → v ≅ w
  → _≅_ {Var Γ ⊕ Trm Γ} (inl v) {Var Δ ⊕ Trm Δ} (inl w)
≅-var⊕trm-inl refl refl = refl

≅-var⊕trm-inr
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → Γ ≅ Δ → t ≅ u
  → _≅_ {Var Γ ⊕ Trm Γ} (inr t) {Var Δ ⊕ Trm Δ} (inr u)
≅-var⊕trm-inr refl refl = refl

≅-ctx-◆ : ◆ ≅ ◆
≅-ctx-◆ = refl

≅-ctx-,
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → Γ , A ≅ Δ , B
≅-ctx-, refl refl = refl

≅-var-z
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → z {Γ} {A} ≅ z {Δ} {B}
≅-var-z refl refl = refl
  
≅-var-s
  : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
  → {Δ : Ctx} {B : Typ Δ} {w : Var Δ}
  → Γ ≅ Δ → A ≅ B → v ≅ w
  → s {Γ} {A} v ≅ s {Δ} {B} w
≅-var-s refl refl refl = refl

≅-typ-Π
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)}
  → Γ ≅ Δ → A ≅ B → F ≅ G
  → Π A F ≅ Π B G
≅-typ-Π refl refl refl = refl

≅-typ-U
  : {Γ : Ctx}
  → {Δ : Ctx}
  → Γ ≅ Δ
  → U {Γ} ≅ U {Δ}
≅-typ-U refl = refl

≅-typ-E
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → Γ ≅ Δ → t ≅ u
  → E t ≅ E u
≅-typ-E refl refl = refl

≅-trm-`
  : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
  → {Δ : Ctx} {B : Typ Δ} {w : Var Δ}
  → Γ ≅ Δ → A ≅ B → v ≅ w
  → ` A v ≅ ` B w
≅-trm-` refl refl refl = refl

≅-trm-ƛ
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm (Γ , A)}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)} {g : Trm (Δ , B)}
  → Γ ≅ Δ → A ≅ B → F ≅ G → f ≅ g
  → ƛ A F f ≅ ƛ B G g
≅-trm-ƛ refl refl refl refl = refl

≅-trm-·
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm Γ} {C : Typ Γ} {t : Trm Γ}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)} {g : Trm Δ} {D : Typ Δ} {u : Trm Δ}
  → Γ ≅ Δ → A ≅ B → F ≅ G → f ≅ g → C ≅ D → t ≅ u
  → · A F f C t ≅ · B G g D u
≅-trm-· refl refl refl refl refl refl = refl

≅-wkn-wkn
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → wkn A ≅ wkn B
≅-wkn-wkn refl refl = refl

≅-wkn-,
  : {Γ : Ctx} {σ : Wkn Γ} {A : Typ Γ}
  → {Δ : Ctx} {τ : Wkn Δ} {B : Typ Δ}
  → Γ ≅ Δ → σ ≅ τ → A ≅ B
  → σ , A ≅ τ , B
≅-wkn-, refl refl refl = refl

≅-sub-sub
  : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ}
  → {Δ : Ctx} {B : Typ Δ} {u : Trm Δ}
  → Γ ≅ Δ → A ≅ B → t ≅ u
  → sub {Γ} {A} t ≅ sub {Δ} {B} u
≅-sub-sub refl refl refl = refl

≅-sub-,
  : {Γ : Ctx} {σ : Sub Γ} {A : Typ Γ}
  → {Δ : Ctx} {τ : Sub Δ} {B : Typ Δ}
  → Γ ≅ Δ → σ ≅ τ → A ≅ B
  → σ , A ≅ τ , B
≅-sub-, refl refl refl = refl

≅-red-red
  : {Γ : Ctx} {A C : Typ Γ}
  → {Δ : Ctx} {B D : Typ Δ}
  → Γ ≅ Δ → A ≅ B → C ≅ D
  → rew A C ≅ rew B D
≅-red-red refl refl refl = refl

≅-red-,
  : {Γ : Ctx} {σ : Rew Γ} {A : Typ Γ}
  → {Δ : Ctx} {τ : Rew Δ} {B : Typ Δ}
  → Γ ≅ Δ → σ ≅ τ → A ≅ B
  → σ , A ≅ τ , B
≅-red-, refl refl refl = refl

≅-wkn-ctx
  : {Γ : Ctx} {σ : Wkn Γ}
  → {Δ : Ctx} {τ : Wkn Δ}
  → Γ ≅ Δ → σ ≅ τ
  → Γ [ σ ] ≅ Δ [ τ ]
≅-wkn-ctx refl refl = refl

≅-sub-ctx
  : {Γ : Ctx} {σ : Sub Γ}
  → {Δ : Ctx} {τ : Sub Δ}
  → Γ ≅ Δ → σ ≅ τ
  → Γ [ σ ] ≅ Δ [ τ ]
≅-sub-ctx refl refl = refl

≅-rew-ctx
  : {Γ : Ctx} {σ : Rew Γ}
  → {Δ : Ctx} {τ : Rew Δ}
  → Γ ≅ Δ → σ ≅ τ
  → Γ [ σ ] ≅ Δ [ τ ]
≅-rew-ctx refl refl = refl

≅-wkn-var
  : {Γ : Ctx} {v : Var Γ} {σ : Wkn Γ}
  → {Δ : Ctx} {w : Var Δ} {τ : Wkn Δ}
  → Γ ≅ Δ → v ≅ w → σ ≅ τ
  → v [ σ ] ≅ w [ τ ]
≅-wkn-var refl refl refl = refl

≅-sub-var
  : {Γ : Ctx} {v : Var Γ} {σ : Sub Γ}
  → {Δ : Ctx} {w : Var Δ} {τ : Sub Δ}
  → Γ ≅ Δ → v ≅ w → σ ≅ τ
  → v [ σ ] ≅ w [ τ ]
≅-sub-var refl refl refl = refl

≅-rew-var
  : {Γ : Ctx} {v : Var Γ} {σ : Rew Γ}
  → {Δ : Ctx} {w : Var Δ} {τ : Rew Δ}
  → Γ ≅ Δ → v ≅ w → σ ≅ τ
  → v [ σ ] ≅ w [ τ ]
≅-rew-var refl refl refl = refl

≅-wkn-typ
  : {Γ : Ctx} {A : Typ Γ} {σ : Wkn Γ}
  → {Δ : Ctx} {B : Typ Δ} {τ : Wkn Δ}
  → Γ ≅ Δ → A ≅ B → σ ≅ τ
  → A [ σ ] ≅ B [ τ ]
≅-wkn-typ refl refl refl = refl

≅-sub-typ
  : {Γ : Ctx} {A : Typ Γ} {σ : Sub Γ}
  → {Δ : Ctx} {B : Typ Δ} {τ : Sub Δ}
  → Γ ≅ Δ → A ≅ B → σ ≅ τ
  → A [ σ ] ≅ B [ τ ]
≅-sub-typ refl refl refl = refl

≅-rew-typ
  : {Γ : Ctx} {A : Typ Γ} {σ : Rew Γ}
  → {Δ : Ctx} {B : Typ Δ} {τ : Rew Δ}
  → Γ ≅ Δ → A ≅ B → σ ≅ τ
  → A [ σ ] ≅ B [ τ ]
≅-rew-typ refl refl refl = refl

≅-wkn-trm
  : {Γ : Ctx} {t : Trm Γ} {σ : Wkn Γ}
  → {Δ : Ctx} {u : Trm Δ} {τ : Wkn Δ}
  → Γ ≅ Δ → t ≅ u → σ ≅ τ
  → t [ σ ] ≅ u [ τ ]
≅-wkn-trm refl refl refl = refl

≅-sub-trm
  : {Γ : Ctx} {t : Trm Γ} {σ : Sub Γ}
  → {Δ : Ctx} {u : Trm Δ} {τ : Sub Δ}
  → Γ ≅ Δ → t ≅ u → σ ≅ τ
  → t [ σ ] ≅ u [ τ ]
≅-sub-trm refl refl refl = refl

≅-rew-trm
  : {Γ : Ctx} {t : Trm Γ} {σ : Rew Γ}
  → {Δ : Ctx} {u : Trm Δ} {τ : Rew Δ}
  → Γ ≅ Δ → t ≅ u → σ ≅ τ
  → t [ σ ] ≅ u [ τ ]
≅-rew-trm refl refl refl = refl

≅-wkn-var⊕trm
  : {Γ : Ctx} {x : Var Γ ⊕ Trm Γ} {σ : Wkn Γ}
  → {Δ : Ctx} {y : Var Δ ⊕ Trm Δ} {τ : Wkn Δ}
  → Γ ≅ Δ → x ≅ y → σ ≅ τ
  → x [ σ ] ≅ y [ τ ]
≅-wkn-var⊕trm refl refl refl = refl

≅-sub-var⊕trm
  : {Γ : Ctx} {x : Var Γ ⊕ Trm Γ} {σ : Sub Γ}
  → {Δ : Ctx} {y : Var Δ ⊕ Trm Δ} {τ : Sub Δ}
  → Γ ≅ Δ → x ≅ y → σ ≅ τ
  → x [ σ ] ≅ y [ τ ]
≅-sub-var⊕trm refl refl refl = refl

≅-rew-var⊕trm
  : {Γ : Ctx} {x : Var Γ ⊕ Trm Γ} {σ : Rew Γ}
  → {Δ : Ctx} {y : Var Δ ⊕ Trm Δ} {τ : Rew Δ}
  → Γ ≅ Δ → x ≅ y → σ ≅ τ
  → x [ σ ] ≅ y [ τ ]
≅-rew-var⊕trm refl refl refl = refl

≅-trm-of-var⊕trm
  : {Γ : Ctx} {A : Typ Γ} {x : Var Γ ⊕ Trm Γ}
  → {Δ : Ctx} {B : Typ Δ} {y : Var Δ ⊕ Trm Δ}
  → Γ ≅ Δ → A ≅ B → x ≅ y
  → trm-of-var⊕trm A x ≅ trm-of-var⊕trm B y
≅-trm-of-var⊕trm refl refl refl = refl
