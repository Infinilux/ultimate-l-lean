import UltimateL_WoodinGHMarkedMap

/-! A graph condition that fixes columns at the canonical name of
each real. No collapse, seed or surjection is mentioned in the condition.
The forward direction changes the graph before selection. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhMarked (ω R f g P : M.Domain) : Prop :=
  ∀ x a b, M.mem x R → GhCodePair ω f g x f a → M.mem b R →
    (Rd_entry_d a b P ↔ GhColumnQuery Z ω R P b x)

theorem gh_marked_graph_exists {ω R f g x E P : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g) (choice : Rcc_d J ω R)
    (xr : M.mem x R) (code : GhSelectedCode (M := M) ω R f g x E P) :
    ∃ φ : Formula 1 2, φ.FreeClosed ∧ ∃ D Q,
      GhGraphTest Z ω R f g x D Q φ ∧ GhMarked Z ω R f g Q := by
  obtain ⟨_,_,Y,F,A,S,wf,_,sub,seed,law,sy,ready⟩ := code
  have all : M.MemberSubset R Y := by
    obtain ⟨p,pair,tc⟩ := seed
    exact wf.transitive R (wf.transitive S sy R
      (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  obtain ⟨G,fn,onto,mark⟩ := gh_marked_surjection Z real idx all
    (fn0_function_l (ZF.modelsKP Z) wf.function) wf.onto
  obtain ⟨D,Q,dr,_,read,edge,collapse⟩ := gh_forward_code Z real idx wf.transitive fn onto
  have normalized : GhSelectedCode (M := M) ω R f g x D Q :=
    ⟨dr,read,Y,G,A,S,collapse,edge,sub,seed,law,sy,ready⟩
  obtain ⟨φ,cl,test⟩ := gh_graph_test_of_code Z real idx choice xr normalized
  refine ⟨φ,cl,D,Q,test,?_⟩
  intro y a b yr ya br
  obtain ⟨B,_,bb⟩ := fn.2.2 b br
  exact (edge a b y B (mark y a yr ya) bb).trans
    (gh_column_query_iff Z real choice all collapse edge bb yr).symm

theorem gh_marked_reads_real {ω R f g P Y F : M.Domain}
    (real : Baire_d J ω R) (choice : Rcc_d J ω R)
    (all : M.MemberSubset R Y) (wf : Wc_map_d R P Y F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (mark : GhMarked Z ω R f g P) {x a b B : M.Domain}
    (xr : M.mem x R) (xa : GhCodePair ω f g x f a) (bb : Rd_entry_d b B F) :
    Rd_entry_d a b P ↔ M.mem x B :=
  (mark x a b xr xa (wf.function.bound_l bb).1).trans
    (gh_column_query_iff Z real choice all wf edge bb xr)

include Z in
theorem gh_code_pair_image {V : Structure.{0}} (D : V.Models ZF)
    (e : FullMap M V) {ω f g x b a : M.Domain} (pair : GhCodePair ω f g x b a) :
    GhCodePair (e.map ω) (e.map f) (e.map g) (e.map x) (e.map b) (e.map a) := by
  refine ⟨(rq_fn_image_l Z D e.map e.inj e.full ω ω a).mp pair.1,?_⟩
  intro i iw p pw q qw r rw' ip iq ir
  obtain ⟨i',hi,rfl⟩ := (e.full ω i).mp iw
  obtain ⟨p',hp,rfl⟩ := (e.full ω p).mp pw
  obtain ⟨q',hq,rfl⟩ := (e.full ω q).mp qw
  obtain ⟨r',hr,rfl⟩ := (e.full ω r).mp rw'
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) D.1
  obtain ⟨fp,gq⟩ := pair.2 i' hi p' hp q' hq r' hr
    ((entry _ _ _).mpr ip) ((entry _ _ _).mpr iq) ((entry _ _ _).mpr ir)
  exact ⟨(entry _ _ _).mp fp,(entry _ _ _).mp gq⟩

#print axioms gh_marked_graph_exists
#print axioms gh_marked_reads_real
#print axioms gh_code_pair_image
end UltimateL.Intro.RankMarker
