import UltimateL_WoodinGHAccordRun

/-! Apply the collision theorem to actual non-OD rivals. The two labels are distinct from the original OD real. Equality of the ordinal answers does not assert equality of cross-model witnesses. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {θ Ω χ ρ μ ν π ζ : M.Domain} (ad : AD_d J)
  (fine : GhFineCountable Z w R D U)

variable {u₁ u₂ r' i' j' a₁ B₁ s₁ κ₁ κ₂ τ₁ τ₂ γ₁ γ₂ Z' : M.Domain}

variable {I : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6200000 in
theorem gh_accord_competition (big : ¬ Kh_counted_d w q)
    (target : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (dh : Kh_counted_d w d) :
    ∃ a B j r κ y z u C v N, M.mem d a ∧ GhHullMap Z w T a B j ∧
      Rd_entry_d r q j ∧ Rd_entry_d x x j ∧ M.IsOrdinal r ∧ M.mem r q ∧
      GhMovingAt Z (ghRichOriginal φ) w x r a B ∧ GhCriticalFirst Z B w κ ∧
      M.mem y R ∧ M.mem z R ∧ ¬ Od_d y ∧ ¬ Od_d z ∧ z ≠ y ∧ y ≠ x ∧ z ≠ x ∧
      GhMovingAt Z (ghRichOriginal φ) w y r u C ∧ GhCriticalFirst Z C w κ ∧
      GhMovingAt Z (ghRichOriginal φ) w z r v N ∧ GhCriticalFirst Z N w κ ∧
      GhAccordRun Z φ w y z r u C v N κ := by
  have hw := gap.real.1
  obtain ⟨a,B,j,r,κ,_,_,da,emb,rq,xx,ord,rh,lt,start,_,_,first,_,_,_,_,_,⟨Ω,hart,_⟩,many⟩ :=
    gh_critical_competition Z φ cl gap wide big target rd inside root test dh
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  obtain ⟨H,hc⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨Q,labels⟩ := gh_accord_labels Z gap.real hc _ closed r κ
  obtain ⟨E,edges⟩ := gh_accord_graph Z φ cl H w Ω
  obtain ⟨D,U,_,_,fine⟩ := gh_martin_od Z gap.real gap.ad gap.dc
  obtain ⟨S,sw,match'⟩ := gh_accord_twice Z gap.dc gap.real hc fine hart.1
    ⟨w,gh_hull_omega_lt Z hw hart⟩ Q E
  obtain ⟨y,u,C,yr,out,non,neq,source,_,crit,_,run⟩ := many S sw
  have ch := (hc C).mpr source.1
  have tr := gh_hc_space_transitive hc
  obtain ⟨_,yc,_⟩ := source.2.2.1.2.2.2.2.2
  have yh := tr C ch y yc
  obtain ⟨p,ph,pack⟩ := gh_accord_state Z (gh_hc_space_closed Z gap.dc gap.real hc)
    yh (tr C ch u source.2.2.1.2.1) ch ((hc r).mpr rh) (tr C ch κ crit.1)
  have py := (labels p y).mpr ⟨ph,yr,non,u,C,pack,source,crit⟩
  have live := gh_accord_live Z gap.dc gap.real hc φ cl hart edges ph pack run
  obtain ⟨p',z,p'h,zr,zy,pz,both⟩ := match' p ph y yr out py live
  obtain ⟨_,_,non',v,N,pack',source',crit'⟩ := (labels p' z).mp pz
  exact ⟨a,B,j,r,κ,y,z,u,C,v,N,da,emb,rq,xx,ord,lt,start,first,yr,zr,non,non',zy,neq,
    fun eq => non' (eq.symm ▸ gap.od),source,crit,source',crit',
    gh_accord_run Z hc φ cl edges ph p'h pack pack' both⟩

#print axioms gh_accord_competition
end UltimateL.Intro.RankMarker
