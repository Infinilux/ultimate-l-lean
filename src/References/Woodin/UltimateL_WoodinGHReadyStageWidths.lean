import UltimateL_WoodinGHReadyFiniteHullBound
import UltimateL_WoodinGHExitRegular
import UltimateL_WoodinGHOmegaBlocks

/-! To bound the height of an actual ready layer it suffices that each
finite Skolem stage has fewer than κ ordinal values. No bound on the
sizes of *individual* ordinals is required. We apply regularity to the
preimages in κ, not to the ambient Skolem ordinals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhHullPreHit / ghHullPreHit_m (R Q j i a) in M :=
  ⟪∃ F y, ∃ r ∈ R, rd_entry0_sat_l(i,F,Q) ∧ rd_entry0_sat_l(r,y,F) ∧
     rd_entry0_sat_l(a,y,j)⟫

set_predicate GhHullPreBound / ghHullPreBound_m (R Q j κ i b) in M :=
  ⟪∀ a ∈ κ, GhHullPreHit(R,Q,j,i,a) → a ∈ b⟫

/- Since κ is the least exit, one of the internal finite stages of
any cover of j''κ must itself hit a cofinal set of indices below κ. -/
set_option maxHeartbeats 1600000 in
theorem gh_hull_one_stage_cofinal {w R θ κ Q j : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (small : ∀ t, M.mem t κ → GhUnionClosed Z w R θ t)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (cover : ∀ a, M.mem a κ → ∃ i, M.mem i w ∧ GhHullPreHit (M := M) R Q j i a) :
    ∃ i, M.mem i w ∧ ∀ b, M.mem b κ → ∃ a, M.mem a κ ∧
      GhHullPreHit (M := M) R Q j i a ∧ ¬ M.mem a b := by
  apply Classical.byContradiction
  intro none
  obtainₛ (point) G,gf,read := ⟪i ∈ w ↦ b ∈ κ | b ∈ κ ∧ GhHullPreBound(R,Q,j,κ,i,b) ∧
    ∀ c ∈ b, ¬ GhHullPreBound(R,Q,j,κ,i,c)⟫ using J
  case total =>
    intro i iw
    obtainₛ D,d := ⟪b ∈ κ | GhHullPreBound(R,Q,j,κ,i,b)⟫
    have ne : ∃ b, M.mem b D := by
      apply Classical.byContradiction
      intro miss
      refine none ⟨i,iw,?_⟩
      intro b bk
      apply Classical.byContradiction
      intro no
      exact miss ⟨b,(d b).mpr ⟨bk,fun a ak h => Classical.byContradiction
        (fun ab => no ⟨a,ak,h,ab⟩)⟩⟩
    obtain ⟨e,ed,min⟩ := KP.mem_minimal_exists_d K ne
    obtain ⟨ek,ie⟩ := (d e).mp ed
    exact ⟨e,ek,ie,fun c ce ic => min c ((d c).mpr ⟨ok.transitive e ek c ce,ic⟩) ce⟩
  case unique =>
    rintro _ _ e c ⟨ek,ie,em⟩ ⟨ck,ic,cm⟩
    rcases KP.ordinal_trichotomy_l K (ok.mem ek) (ok.mem ck) with eq|lt|lt
    · exact eq
    · exact (cm e lt ie).elim
    · exact (em c lt ic).elim
  obtain ⟨b,bk,gb⟩ := gh_exit_short_bound Z real ad dc th ok small bad wk gf
  obtain ⟨i,iw,h⟩ := cover b bk
  obtain ⟨c,_,ic⟩ := gf.2.2 i iw
  have bc := ((read i c).mp ic).2.2.1 b bk h
  exact KP.mem_irrefl_d K b ((ok.mem bk).transitive c (gb i c ic) b bc)

set_option maxHeartbeats 1600000 in
theorem gh_ready_below_exit_of_finite_stage_widths {w R θ κ Q β S T U j : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (small : ∀ t, M.mem t κ → GhUnionClosed Z w R θ t)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (jF : M.IsSetInjectionFromTo J j T U)
    (ordinal : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j → M.IsOrdinal y)
    (stages : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j →
      ∃ i, M.mem i w ∧ ∃ F, Rd_entry_d i F Q ∧ ∃ r, M.mem r R ∧ Rd_entry_d r y F)
    (each : ∀ i, M.mem i w → ∃ D ℓ, M.mem ℓ κ ∧ M.CardinalLessOrEqual J D ℓ ∧
      ∀ F r y, Rd_entry_d i F Q → M.mem r R → Rd_entry_d r y F → M.IsOrdinal y → M.mem y D) :
    M.mem β κ := by
  apply Classical.byContradiction
  intro low
  have inn a (ak : M.mem a κ) : M.mem a T :=
    Classical.byContradiction (fun at' =>
      low ((gh_native_jensen_ready_below_iff Z lev tr st ready ok).mpr ⟨a,ak,at'⟩))
  have cover a (ak : M.mem a κ) : ∃ i, M.mem i w ∧ GhHullPreHit (M := M) R Q j i a := by
    obtain ⟨y,_,ay⟩ := jF.1.2.2 a (inn a ak)
    obtain ⟨i,iw,F,iF,r,rr,ry⟩ := stages a y (inn a ak) (ok.mem ak) ay
    exact ⟨i,iw,F,y,r,rr,iF,ry,ay⟩
  obtain ⟨i,iw,cof⟩ := gh_hull_one_stage_cofinal Z real ad dc th ok wk small bad cover
  obtain ⟨D,ℓ,lk,⟨g,gf⟩,width⟩ := each i iw
  obtainₛ A,hit := ⟪a ∈ κ | GhHullPreHit(R,Q,j,i,a)⟫
  have sub : M.MemberSubset A κ := fun a ha => ((hit a).mp ha).1
  obtainₛ (point) H,hf,read := ⟪a ∈ A ↦ y ∈ D | rd_entry0_sat_l(a,y,j)⟫ using J
  case value =>
    intro a ha
    obtain ⟨ak,F,y,r,rr,iF,ry,ay⟩ := (hit a).mp ha
    exact ⟨y,width F r y iF rr ry (ordinal a y (inn a ak) (ok.mem ak) ay),ay,
      fun v hv => jF.1.1.2 a y v ay hv⟩
  have inj : M.IsSetInjectionFromTo J H A D :=
    ⟨hf,fun a b y ay by' => jF.2 a b y ((read a y).mp ay).2 ((read b y).mp by').2⟩
  obtainₛ (point) h,hh,rh := ⟪a ∈ A ↦ x ∈ κ | GhEqual(a,x)⟫ using J
  case value => exact fun a ha => ⟨a,sub a ha,rfl,fun x ax => ax⟩
  obtain ⟨b,bk,bd⟩ := gh_small_assignment_bound Z (gh_exit_regular Z real ad dc th ok small bad)
    lk (ZF.exists_compositionInjection Z J inj gf) (fn0_of_function_l K hh)
  obtain ⟨a,ak,p,nab⟩ := cof b bk
  have ha := (hit a).mpr ⟨ak,p⟩
  exact nab (bd a a ((rh a a).mpr ⟨ha,rfl⟩))

#print axioms gh_hull_one_stage_cofinal
#print axioms gh_ready_below_exit_of_finite_stage_widths
end UltimateL.Intro.RankMarker
