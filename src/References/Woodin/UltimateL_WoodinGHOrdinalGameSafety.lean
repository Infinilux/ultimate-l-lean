import UltimateL_WoodinGHFirstGap
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! Open/safety games in an arbitrary ZF model. At a state z the challenger
chooses an ordinal a, then the defender chooses an E-successor. Failure
to respond is a loss for the defender. No wellordering of a powerset,
choice of strategies, or externally well-founded model is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSafetyEdge / ghSafetyEdge_m (E z a t) in M :=
  ⟪∃ p, kpair0_sat_l(p,z,a) ∧ rd_entry0_sat_l(p,t,E)⟫

set_predicate GhSafetyLayer / ghSafetyLayer_m (W α E H Y) in M :=
  ⟪∀ z, z ∈ Y ↔ z ∈ W ∧ (¬ ∃ j, GhAtStage(H,z,j)) ∧
      ∃ a ∈ α, ∀ t ∈ W, GhSafetyEdge(E,z,a,t) → ∃ j, GhAtStage(H,t,j)⟫

variable {W α E H δ D : M.Domain}

include Z in
theorem gh_safety_layers (W α E : M.Domain) (ord : M.IsOrdinal δ) :
    ∃ H, M.IsRecursiveSequence J (GhSafetyLayer (M:=M) W α E) H δ := by
  let φ : BinarySchema 3 := ⟨closedₛ ghSafetyLayer_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [W,α,E].get i,fun _ => W⟩
  have read h y : φ.denote ρ h y ↔ GhSafetyLayer (M:=M) W α E h y := by
    simp only [schema_eval,φ]
    exact ghSafetyLayer_sat_l Z.1 _ _ _ _ _ _
  have total : M.IsClassFunctionOnTransfiniteSequences J (φ.denote ρ) := by
    intro h _
    obtainₛ Y,y := ⟪z ∈ W | (¬ ∃ j, GhAtStage(h,z,j)) ∧
      ∃ a ∈ α, ∀ t ∈ W, GhSafetyEdge(E,z,a,t) → ∃ j, GhAtStage(h,t,j)⟫
    exact ⟨Y,(read h Y).mpr y,fun B hb =>
      Z.1.eq_of_same_members B Y fun z => ((read h B).mp hb z).trans (y z).symm⟩
  obtain ⟨H,h,g⟩ := ZF.recursiveSequence_exists Z J ρ φ total ord
  refine ⟨H,h,fun i it y iy => ?_⟩
  obtain ⟨L,r,m⟩ := g i it y iy
  exact ⟨L,r,(read L y).mp m⟩

variable (seq : M.IsRecursiveSequence J (GhSafetyLayer (M:=M) W α E) H δ)
include seq in
theorem gh_safety_step {i} (it : M.mem i δ) (z : M.Domain) :
    GhAtStage (M:=M) H z i ↔ M.mem z W ∧ (¬ ∃ j, M.mem j i ∧ GhAtStage (M:=M) H z j) ∧
      ∃ a, M.mem a α ∧ ∀ t, M.mem t W → GhSafetyEdge (M:=M) E z a t →
        ∃ j, M.mem j i ∧ GhAtStage (M:=M) H t j := by
  obtain ⟨Y,iy⟩ := (seq.1.2.2 i).mp it
  obtain ⟨L,cut,law⟩ := seq.2 i it Y iy
  have read t : (∃ j, GhAtStage (M:=M) L t j) ↔
      ∃ j, M.mem j i ∧ GhAtStage (M:=M) H t j := exists_congr fun _ => gh_stage_restrict Z cut
  have yz : GhAtStage (M:=M) H z i ↔ M.mem z Y :=
    ⟨fun ⟨X,ix,zx⟩ => seq.1.2.1.2 i X Y ix iy ▸ zx,fun zy => ⟨Y,iy,zy⟩⟩
  exact (yz.trans (law z)).trans (and_congr_right fun _ =>
    and_congr (not_congr (read z)) (exists_congr fun _ => and_congr_right fun _ =>
      forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun _ => read t))

include seq in
theorem gh_safety_rank_unique {z i j : M.Domain} (it : M.mem i δ) (jt : M.mem j δ)
    (h : GhAtStage (M:=M) H z i) (k : GhAtStage (M:=M) H z j) : i = j := by
  rcases seq.1.1.compare_eq_l Z.1 it jt with eq|ij|ji
  · exact eq
  · exact (((gh_safety_step Z seq jt z).mp k).2.1 ⟨i,ij,h⟩).elim
  · exact (((gh_safety_step Z seq it z).mp h).2.1 ⟨j,ji,k⟩).elim

include seq in
theorem gh_safety_gap {P : M.Domain} (pow : M.IsPowerSetOf P W)
    (hart : M.IsHartogsNumber J δ P) :
    ∃ i, M.mem i δ ∧ ¬ ∃ z, GhAtStage (M:=M) H z i := by
  apply Classical.byContradiction
  intro no
  have full i (it : M.mem i δ) : ∃ z, GhAtStage (M:=M) H z i :=
    Classical.byContradiction fun h => no ⟨i,it,h⟩
  have inj : M.IsSetInjectionFromTo J H δ P := by
    refine ⟨⟨seq.1.2.1,seq.1.2.2,?_⟩,?_⟩
    · intro i it
      obtain ⟨Y,iy⟩ := (seq.1.2.2 i).mp it
      exact ⟨Y,(pow Y).mpr fun z zy =>
        ((gh_safety_step Z seq it z).mp ⟨Y,iy,zy⟩).1,iy⟩
    · intro i j Y iy jy
      have it := (seq.1.2.2 i).mpr ⟨Y,iy⟩
      have jt := (seq.1.2.2 j).mpr ⟨Y,jy⟩
      obtain ⟨z,X,ix,zx⟩ := full i it
      obtain rfl := seq.1.2.1.2 i X Y ix iy
      exact gh_safety_rank_unique Z seq it jt (z:=z) ⟨X,ix,zx⟩ ⟨X,jy,zx⟩
  exact KP.mem_irrefl_d K δ ((hart.2 δ hart.1).mpr ⟨H,inj⟩)


set_predicate GhSafetyReply / ghSafetyReply_m (W E D z a) in M :=
  ⟪∀ i, rd_entry0_sat_l(z,i,D) → ∀ t ∈ W, GhSafetyEdge(E,z,a,t) →
    ∃ j ∈ i, rd_entry0_sat_l(t,j,D)⟫

structure GhSafetySolution (W α E : M.Domain) where
  δ : M.Domain
  D : M.Domain
  τ : M.Domain
  ord : M.IsOrdinal δ
  bounds : ∀ z i, Rd_entry_d z i D → M.mem z W ∧ M.mem i δ
  moves : Fn0_d W α τ
  down : ∀ z a, Rd_entry_d z a τ → GhSafetyReply (M:=M) W E D z a
  live : ∀ z, M.mem z W → (¬ ∃ i, Rd_entry_d z i D) →
    ∀ a, M.mem a α → ∃ t, M.mem t W ∧ GhSafetyEdge (M:=M) E z a t ∧ ¬ ∃ i, Rd_entry_d t i D

include Z in
theorem gh_safety_solution (W E : M.Domain) (oa : M.IsOrdinal α) (ne : ∃ a, M.mem a α) :
    Nonempty (GhSafetySolution (M:=M) W α E) := by
  obtainₛ P,pow := ⟪𝒫(W)⟫
  obtain ⟨δ,hart⟩ := ZF.exists_hartogsNumber Z J P
  obtain ⟨H,seq⟩ := gh_safety_layers Z W α E hart.1
  obtain ⟨k,kd,empty⟩ := gh_safety_gap Z seq pow hart
  obtain ⟨D,prior⟩ := gh_prior_exists Z W H k
  have ok := hart.1.mem kd
  have read z i := gh_prior_read Z (x:=z) (i:=i) prior
  have all z (zw : M.mem z W) : ∃ a, M.mem a α ∧ GhSafetyReply (M:=M) W E D z a := by
    by_cases hit : ∃ i, Rd_entry_d z i D
    · obtain ⟨i,zi⟩ := hit
      obtain ⟨_,ik,layer⟩ := (read z i).mp zi
      have id := hart.1.transitive k kd i ik
      obtain ⟨_,_,a,aa,down⟩ := (gh_safety_step Z seq id z).mp layer
      refine ⟨a,aa,?_⟩
      intro j zj t tw edge
      obtain ⟨_,jk,other⟩ := (read z j).mp zj
      obtain rfl := gh_safety_rank_unique Z seq id (hart.1.transitive k kd j jk) layer other
      obtain ⟨l,li,tl⟩ := down t tw edge
      exact ⟨l,li,(read t l).mpr ⟨tw,ok.transitive i ik l li,tl⟩⟩
    · obtain ⟨d,da⟩ := ne
      exact ⟨d,da,fun i zi => (hit ⟨i,zi⟩).elim⟩
  obtainₛ (point) τ,tf,table := ⟪z ∈ W ↦ a ∈ α | GhSafetyReply(W,E,D,z,a) ∧ a ∈ α ∧
    ∀ b ∈ a, ¬ GhSafetyReply(W,E,D,z,b)⟫ using J
  case total =>
    intro z zw
    obtainₛ X,law := ⟪a ∈ α | GhSafetyReply(W,E,D,z,a)⟫
    obtain ⟨a,aa,hit⟩ := all z zw
    obtain ⟨b,bx,min⟩ := KP.mem_minimal_exists_d K ⟨a,(law a).mpr ⟨aa,hit⟩⟩
    obtain ⟨ba,good⟩ := (law b).mp bx
    exact ⟨b,good,ba,fun c cb h =>
      min c ((law c).mpr ⟨oa.transitive b ba c cb,h⟩) cb⟩
  case unique =>
    rintro _ _ b c ⟨good,ba,least⟩ ⟨other,ca,small⟩
    rcases oa.compare_eq_l Z.1 ba ca with eq|bc|cb
    · exact eq
    · exact (small b bc good).elim
    · exact (least c cb other).elim
  refine ⟨⟨k,D,τ,ok,?_,fn0_of_function_l K tf,?_,?_⟩⟩
  · intro z i zi
    obtain ⟨zw,ik,_⟩ := (read z i).mp zi
    exact ⟨zw,ik⟩
  · exact fun z a za => ((table z a).mp za).2.1
  · intro z zw safe a aa
    apply Classical.byContradiction
    intro stuck
    refine empty ⟨z,(gh_safety_step Z seq kd z).mpr ⟨zw,?_,a,aa,?_⟩⟩
    · rintro ⟨i,ik,at'⟩
      exact safe ⟨i,(read z i).mpr ⟨zw,ik,at'⟩⟩
    · intro t tw edge
      have hit : ∃ j, Rd_entry_d t j D := Classical.byContradiction fun h => stuck ⟨t,tw,edge,h⟩
      obtain ⟨j,tj⟩ := hit
      exact ⟨j,((read t j).mp tj).2⟩

#print axioms gh_safety_layers
#print axioms gh_safety_gap
#print axioms gh_safety_solution
end UltimateL.Intro.RankMarker
