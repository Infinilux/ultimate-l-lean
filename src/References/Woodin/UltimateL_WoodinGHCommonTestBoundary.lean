import UltimateL_WoodinGHUnpresentedTests
import UltimateL_WoodinGHCommonBound
import UltimateL_WoodinGHWilsonTree
import UltimateL_WoodinGHEscapeDerivation

/-! One common lower bound for all upper solutions, including solutions
with a different decoder. Any projection in the entire upper cone forces
a concrete failure of uniformization at its alphabet. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Finite constructions using signed continuous inverse images and projections
along closed relations. A step may change its input set and its parameters. -/
inductive GhBuiltFrom {M : Structure.{0}} (Z : M.Models ZF) (w R I X : M.Domain) : M.Domain → Prop where
  | base : GhBuiltFrom Z w R I X X
  | preimage {Y E} : GhBuiltFrom Z w R I X Y → GhSignedReducible Z R I E Y →
      GhBuiltFrom Z w R I X E
  | complement {Y E} : GhBuiltFrom Z w R I X Y →
      (∀ x, M.mem x E ↔ M.mem x R ∧ ¬ M.mem x Y) → GhBuiltFrom Z w R I X E
  | project {Y E G} : GhBuiltFrom Z w R I X Y → M.MemberSubset E R →
      (∀ x, Fn0_d w w x → (M.mem x E ↔
        ∃ y, Fn0_d w w y ∧ GhClosedPair (M := M) w G x y ∧ M.mem y Y)) →
      GhBuiltFrom Z w R I X E

theorem gh_presented_of_built_from {w R θ I X Y : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Fseq_space_d J w w I) (pres : GhPresented Z w R θ X)
    (built : GhBuiltFrom Z w R I X Y) : GhPresented Z w R θ Y := by
  induction built with
  | base => exact pres
  | preimage _ red ih => exact gh_presented_down Z real ad dc th idx ih red
  | complement _ read ih => exact (gh_plain_complement Z real ad dc th ih read).1
  | project _ sub read ih =>
    exact (gh_plain_project Z real ad dc th (gh_denormalize Z real ad dc th ih) sub read).1

def GhHardCone (w R θ I D : M.Domain) : Prop :=
  ∀ Y, M.MemberSubset Y R → GhSignedReducible Z R I D Y →
    ¬ GhWeakHom Z w θ Y ∧
    ∀ p Q H T, M.mem p θ → M.IsCartesianProduct J Q w p →
      Fseq_space_d J w Q H → Tree_d H T →
      (∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x Y)) →
      ¬ GhMeasureCover Z w R p ∧ GhEscapeObstruction Z w R p

theorem gh_hard_cone {w R θ I D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Fseq_space_d J w w I) (no : ¬ GhPresented Z w R θ D) :
    GhHardCone Z w R θ I D := by
  intro Y yr red
  have miss : ¬ GhPresented Z w R θ Y := fun pres =>
    no (gh_presented_down Z real ad dc th idx pres red)
  refine ⟨fun weak => miss (gh_weak_to_strong Z dc real ad th yr weak),?_⟩
  intro p Q H T pt pair space tree test
  have bad : ¬ GhMeasureCover Z w R p :=
    fun cover => miss (gh_wilson_tree Z dc real ad th pt pair space cover yr tree test)
  exact ⟨bad,gh_escape_obstruction Z real ad dc th pt bad⟩

def GhCommonTestBoundary : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ V.SatisfiesSentence traceSentence ∧ Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R Γ A S, Baire_d (pairs C) w R ∧ TopGamma (M := V) w R Γ ∧ V.mem A Γ ∧
      ∃ s : Seed (M := V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D s.transitive
      let L := relativeModel D S
      let U := s.real D
      let HZ := ZFC.models_zf_l (hod_zfc B)
      ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
      let K := d.model HZ
      Equiv V K ∧ Ultimate (ZFC.models_zf_l k) ∧
      K.SatisfiesSentence traceSentence ∧
      ∃ v r P, Baire_d (pairs k) v r ∧ GhFailureSet k v r P ∧
        UniversalBaire (M := K) v r P ∧ (∃ x, K.mem x P) ∧
        Baire_d (kp_pair_l (ZF.modelsKP B)) v.val.val U ∧
        ∃ θ, Theta (kp_pair_l (ZF.modelsKP B)) U θ ∧
        ∃ I D₀ C₀ β, Fseq_space_d (kp_pair_l (ZF.modelsKP B)) v.val.val v.val.val I ∧
          L.MemberSubset D₀ U ∧ ¬ GhPresented B v.val.val U θ D₀ ∧
          GhInitial B v.val.val U θ C₀ ∧ GhPoolCover B U C₀ ∧
          L.mem β θ ∧ GhInitial B v.val.val U β C₀ ∧
          (∀ Y, L.MemberSubset Y U →
            (L.mem Y C₀ ↔ ¬ GhSignedReducible B U I D₀ Y)) ∧
          GhHardCone B v.val.val U θ I D₀ ∧
          (∀ X Y, L.MemberSubset X U → L.MemberSubset Y U →
            GhBuiltFrom B v.val.val U I X Y →
            GhSignedReducible B U I D₀ Y → GhSignedReducible B U I D₀ X) ∧
        ∀ x, K.mem x P → ∀ f g, Kc_index_d (pairs k) v f g →
          (∃ E, L.MemberSubset E U ∧ GhFixedGoal (M := L) x.val.val f.val.val g.val.val E U) ∧
          ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E, L.MemberSubset E U →
            Rt_truth_d E U (ghTraceReal φ cl) (fun j => [x.val.val,f.val.val,g.val.val].get j) →
            GhSignedReducible B U I D₀ E



set_option maxHeartbeats 4000000 in
theorem gh_common_test_boundary (gap : GhUnpresentedTests) : GhCommonTestBoundary := by
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,eq,uk,tk,v,r,P,low,read,ubP,ne,up,θ,th,all⟩ := gap
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨sub,ub⟩ := (top A).mp ag
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  have mn : GhDegreeMinimum B U I :=
    gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up index
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  obtain ⟨⟨Y,yr,yes⟩,miss⟩ := all x xp f g idx
  have no := miss decode decode_closed Y yes
  obtain ⟨D₀,dr,absent,first⟩ := gh_first_omission B up ad dc th index mn yr no
  obtain ⟨C₀,initial⟩ := gh_initial B v.val.val U θ
  have cover := gh_initial_cover B up ad dc th index mn initial yr no
  obtain ⟨s,hs⟩ := seed_exists B a U
  have complete : ∀ y : L.Domain, La_d s y := by
    have eqs : s.val = S := (hs.image D B (la_inner_l D t.transitive)).unique D t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  have au : L.MemberSubset a U := fun y hy => sub y.val hy
  obtain ⟨β,bt,bound⟩ := gh_support_bound B up th au hs complete initial cover
  refine ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,eq,uk,tk,v,r,P,low,read,ubP,⟨x,xp⟩,up,θ,th,
    I,D₀,C₀,β,index,dr,absent,initial,cover,bt,bound,
    fun E er => (initial E).trans ((and_iff_right er).trans (first E er)),
    gh_hard_cone B up ad dc th index absent,?_,?_⟩
  · intro X E xs es built red
    apply Classical.byContradiction
    intro small
    have pres := gh_presented_of_built_from B up ad dc th index ((first X xs).mpr small) built
    exact (first E es).mp pres red
  intro y yp i j ij
  obtain ⟨start,fail⟩ := all y yp i j ij
  refine ⟨start,?_⟩
  intro φ cl E er pass
  exact Classical.byContradiction fun nred => fail φ cl E pass ((first E er).mpr nred)

theorem gh_separation_of_no_common_test_boundary (no : ¬ GhCommonTestBoundary) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests (fun gap => no (gh_common_test_boundary gap))

#print axioms gh_presented_of_built_from
#print axioms gh_hard_cone
#print axioms gh_common_test_boundary
#print axioms gh_separation_of_no_common_test_boundary
end UltimateL.Intro.RankMarker
