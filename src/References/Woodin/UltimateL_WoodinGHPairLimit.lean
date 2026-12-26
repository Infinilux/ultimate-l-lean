import UltimateL_WoodinGHOptimalLimit

/-! Canonical simultaneous limits for pairs of sequences, with a
numbering of the first alphabet. The input need not be OD. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w N H D β p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idn : ∀ i, M.mem i w → Rd_entry_d i i N)
    (single : ∀ i a b, Rd_entry_d i a N → Rd_entry_d i b N → a = b)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (inj : M.IsSetInjectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d w D F ∧ Fn0_d w p t)
    (ne : ∃ F t, Rd_entry_d F t W)

set_predicate GhFirstLimit / ghFirstLimit_m (w W N H F) in M :=
  ⟪∀ i U, rd_entry0_sat_l(i,U,F) ↔ i ∈ w ∧ GhChosenRow(w,W,N,H,i,U)⟫

include Z in
theorem gh_first_limit_unique (ff : Fn0_d w D F) (gf : Fn0_d w D G)
    (a : GhFirstLimit (M := M) w W N H F) (b : GhFirstLimit (M := M) w W N H G) :
    F = G :=
  (fn0_function_l K ff).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K gf).1.1
    fun i U => (a i U).trans (b i U).symm

include hw idn single ob op inj ok ne in
set_option maxHeartbeats 800000 in
theorem gh_pair_limit :
    ∃ F t, Fn0_d w D F ∧ Fn0_d w p t ∧ GhFirstLimit (M := M) w W N H F ∧
      ∀ n, M.mem n w → ∃ G u, Rd_entry_d G u W ∧ GhAgree n F G ∧ GhAgree n t u := by
  have scan : GhSlotScan (M := M) w w N := ⟨fun i iw => ⟨i,iw,idn i iw⟩,single⟩
  have all := gh_optimal_stages Z hw scan ob op inj ok ne
  obtainₛ (point) F,fn,read := ⟪i ∈ w ↦ U ∈ D | GhChosenRow(w,W,N,H,i,U)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,h,jw⟩ := hw.1.2 i iw
    obtain ⟨G,u,g⟩ := all j jw
    obtain ⟨U,ud,iu⟩ := (ok G u g.1).1.2.1 i iw
    refine ⟨U,ud,⟨j,jw,i,h.predecessor_mem,idn i iw,G,u,g,iu⟩,?_⟩
    rintro V ⟨l,lw,k,kl,ki,A,y,a,iv⟩
    obtain rfl := single k k i (idn k (hw.transitive K l lw k kl)) ki
    have same := (gh_optimal_entries Z hw scan inj ok jw lw g a h.predecessor_mem kl).1 k ki V
    exact (fn0_function_l K (ok G u g.1).1).1.2 _ _ _ iu (same.mpr iv)
  have ff := fn0_of_function_l K fn
  obtain ⟨t,tf,rank⟩ := gh_optimal_ranks Z hw ob op ok ne scan inj
  refine ⟨F,t,ff,tf,read,?_⟩
  intro n nw
  obtain ⟨G,u,h⟩ := all n nw
  obtain ⟨gf,uf⟩ := ok G u h.1
  refine ⟨G,u,h.1,?_,?_⟩
  · intro i hi a
    have iw := hw.transitive K n nw i hi
    have transfer {b} (ib : Rd_entry_d i b G) : Rd_entry_d i b F :=
      (read i b).mpr ⟨iw,n,nw,i,hi,idn i iw,G,u,h,ib⟩
    refine ⟨?_,transfer⟩
    intro ia
    obtain ⟨b,_,ib⟩ := gf.2.1 i iw
    exact fn.1.2 _ _ _ (transfer ib) ia ▸ ib
  · intro i hi a
    have transfer {b} (ib : Rd_entry_d i b u) : Rd_entry_d i b t :=
      (rank i b).mpr ⟨(uf.bound_l ib).1,n,nw,hi,G,u,h,ib⟩
    refine ⟨?_,transfer⟩
    intro ia
    obtain ⟨b,_,ib⟩ := uf.2.1 i (tf.bound_l ia).1
    exact (fn0_function_l K tf).1.2 _ _ _ (transfer ib) ia ▸ ib

#print axioms gh_first_limit_unique
#print axioms gh_pair_limit
end UltimateL.Intro.RankMarker
