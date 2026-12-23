import UltimateL_WoodinGHCriticalGrowth

/-! Each of the two moving replies can send the critical point above an independently chosen HC challenge. -/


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

include Z hw in
theorem gh_critical_support (bh : Kh_counted_d w B) (dh : Kh_counted_d w d) :
    ∃ A D e, Kh_counted_d w A ∧ M.TransitiveSet A ∧ M.mem D A ∧ M.mem e A ∧
      M.TransitiveSet D ∧ M.mem B D ∧ M.mem d D ∧ M.IsSetInjectionFromTo J e D w := by
  obtain ⟨D,td,sd,bd,dd⟩ := gh_hull_support Z hw bh dh
  have hd := gh_counted_subset Z hw td sd (show M.MemberSubset D D from fun _ => id)
  obtain ⟨e,eh,inj⟩ := gh_critical_counted_injection Z hw hd
  obtain ⟨A,ta,sa,da,ea⟩ := gh_hull_support Z hw hd eh
  exact ⟨A,D,e,gh_counted_subset Z hw ta sa (fun _ => id),ta,da,ea,td,bd,dd,inj⟩

def GhCriticalLeg (w x r a B κ d A N s h τ H : M.Domain) : Prop :=
  Kh_counted_d w A ∧ M.TransitiveSet A ∧ M.mem B A ∧ M.mem d A ∧
  Kh_counted_d w N ∧ Kh_counted_d w h ∧ GhEchoArrow Z false w x a B r A N s h ∧
  GhMovePoint (M:=M) (ghRichOriginal φ) N s x ∧ Rd_entry_d κ τ h ∧ GhCriticalFirst Z N w τ ∧
  GhCriticalMeasure Z w B h κ H ∧ M.mem κ τ ∧
  (∀ i, M.mem i B → M.IsOrdinal i → M.mem i τ) ∧
  (∀ i, M.mem i d → M.IsOrdinal i → M.mem i τ) ∧ (M.IsOrdinal d → M.mem d τ)

include hw cl in
set_option maxHeartbeats 3400000 in
theorem gh_critical_leg (ta : M.TransitiveSet a) (wa : M.mem w a)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (ab : M.mem a B)
    (start : GhMovePoint (M:=M) (ghRichOriginal φ) B r x)
    (first : GhCriticalFirst Z B w κ) (ah : Kh_counted_d w A) (tA : M.TransitiveSet A)
    (da : M.mem D A) (ea : M.mem e A) (td : M.TransitiveSet D)
    (bd : M.mem B D) (dd : M.mem d D) (inj : M.IsSetInjectionFromTo J e D w)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (arrow : GhEchoArrow Z false w x a B r A N s h) :
    ∃ τ H, GhCriticalLeg Z φ w x r a B κ d A N s h τ H := by
  obtain ⟨point,τ,H,kt,first',measure,high⟩ := gh_critical_growth Z hw φ cl ta wa bh tb ab start
    first td bd inj arrow (arrow.1 A arrow.2.2.1 e ea)
  exact ⟨τ,H,ah,tA,tA D da B bd,tA D da d dd,nh,hh,arrow,point,kt,first',measure,
    high κ (td B bd κ first.1) first.2.1,fun i ib => high i (td B bd i ib),
    fun i id' => high i (td d dd i id'),high d dd⟩

def GhCriticalRun (w x r a B κ : M.Domain) : Prop :=
  ∀ d, Kh_counted_d w d → ∃ A N s h τ H, GhCriticalLeg Z φ w x r a B κ d A N s h τ H ∧
    ∀ g, Kh_counted_d w g → ∃ L T t k γ G, GhCriticalLeg Z φ w x s A N τ g L T t k γ G

include hw cl in
set_option maxHeartbeats 4100000 in
theorem gh_critical_run (saved : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (first : GhCriticalFirst Z B w κ) : GhCriticalRun Z φ w x r a B κ := by
  obtain ⟨bh,⟨ta,wa,_⟩,⟨tb,ab,wb,_,_,start⟩,more⟩ := saved
  intro d dh
  obtain ⟨A,D,e,ah,tA,da,ea,td,bd,dd,inj⟩ := gh_critical_support Z hw bh dh
  obtain ⟨N,s,h,nh,hh,arrow,ext⟩ := more A ah
  obtain ⟨τ,H,leg⟩ := gh_critical_leg Z hw φ cl ta wa bh tb ab start first ah tA da ea td bd dd
    inj nh hh arrow
  refine ⟨A,N,s,h,τ,H,leg,?_⟩
  obtain ⟨_,_,ba,_,_,_,_,point,_,next,_⟩ := leg
  intro g gh
  obtain ⟨L,X,u,lh,tl,xl,ul,tx,nx,gx,fn⟩ := gh_critical_support Z hw nh gh
  obtain ⟨T,t,k,th,kh,rep⟩ := ext L lh
  exact ⟨L,T,t,k,gh_critical_leg Z hw φ cl tA (tA B ba w wb) nh arrow.1 arrow.2.2.1 point
    next lh tl xl ul tx nx gx fn th kh rep⟩

#print axioms gh_critical_support
#print axioms gh_critical_leg
#print axioms gh_critical_run
end UltimateL.Intro.RankMarker
