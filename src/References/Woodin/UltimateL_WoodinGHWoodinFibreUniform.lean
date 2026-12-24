import UltimateL_WoodinGHWoodinFibreColumns
import UltimateL_WoodinGHWoodinLocalParameters
import UltimateL_WoodinGHWoodinProductTruth

/-! Internal representatives on the actual product index domain. In
particular the table for an exterior point is an object-model relation,
*not* an axiom asserting that an external predicate is internally coded. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

theorem gh_wide_fibre_sections {w S D P F : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d J w w S)
    (params : Fn0_d D P F) (ord : ∀ i p, Rd_entry_d i p F → Ob_d p i) :
    ∃ B O z L C : Section D F, ∀ i : Index D,
      GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i) := by
  have ground i p (ip : Rd_entry_d i p F) := And.intro (gh_wide_fseq_hod Z hw space p) (ord i p ip)
  have column (k : Nat) : ∃ s : Section D F, ∀ i : Index D, ∀ B O z L C,
      GhWideFibre Z w S (param params i) i.val B O z L C → val s i = ghWidePick k B O z L C := by
    obtain ⟨A,G,fn,h,read⟩ := gh_wide_internal_column Z k hw space params ground
    let s : Section D F := ⟨A,G,fn,h⟩
    exact ⟨s,fun i => read i.val _ _ (param_entry params i) (val_entry s i)⟩
  obtain ⟨B,bf⟩ := column 0; obtain ⟨O,of'⟩ := column 1; obtain ⟨z,zf⟩ := column 2
  obtain ⟨L,lf⟩ := column 3; obtain ⟨C,cf⟩ := column 4
  refine ⟨B,O,z,L,C,fun i => ?_⟩
  obtain ⟨b,o,t,l,c,row,_,_,_⟩ := gh_wide_fibre_exists Z hw space
    (gh_wide_fseq_hod Z hw space (param params i)) (ord _ _ (param_entry params i))
  have be : val B i=b.val := bf i _ _ _ _ _ row
  have oe : val O i=o.val := of' i _ _ _ _ _ row
  have ze : val z i=t.val := zf i _ _ _ _ _ row
  have le : val L i=l.val := lf i _ _ _ _ _ row
  have ce : val C i=c.val := cf i _ _ _ _ _ row
  rw [be,oe,ze,le,ce]
  exact row

set_predicate GhWidePointEntry / ghWidePointEntry_m (w S D gb gl x i q) in M using Z, K, Z.1, J :=
  ⟪i ∈ D ∧ x ∈ i ∧ ∃ b l, rd_entry0_sat_l(i,b,gb) ∧ rd_entry0_sat_l(i,l,gl) ∧
    q ∈ b ∧ GhWideAt(w,S,l,q,x)⟫

theorem gh_wide_internal_point_relation {D F : M.Domain} (w S : M.Domain) (B L : Section D F) (x : M.Domain) :
    ∃ T, (∀ i q, Rd_entry_d i q T → M.mem i D) ∧ ∀ (i : Index D) q,
      Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x := by
  let G := B.graph
  let H := L.graph
  let A := B.bound
  obtainₛ V,un := ⟪⋃A⟫
  obtainₛ W,wr := ⟪D ∪ V⟫
  obtainₛ T,rel,law := ⟪i,q ∈ W | GhWidePointEntry(w,S,D,G,H,x,i,q)⟫ using J
  refine ⟨T,fun i q iq => ((law i q).mp iq).2.2.1,?_⟩
  intro i q
  constructor
  · intro iq
    obtain ⟨_,_,_,xi,b,l,ib,il,qb,at'⟩ := (law i.val q).mp iq
    have be := value_eq Z B ib
    have le := value_eq Z L il
    exact ⟨xi,be.symm ▸ qb,le.symm ▸ at'⟩
  · rintro ⟨xi,qb,at'⟩
    have bw := (B.fn.bound_l (val_entry B i)).2
    exact (law i.val q).mpr ⟨(wr i.val).mpr (.inl i.property),(wr q).mpr (.inr ((un q).mpr ⟨_,bw,qb⟩)),
      i.property,xi,_,_,val_entry B i,val_entry L i,qb,at'⟩

#print axioms gh_wide_fibre_sections
#print axioms gh_wide_internal_point_relation
end UltimateL.Intro.RankMarker
