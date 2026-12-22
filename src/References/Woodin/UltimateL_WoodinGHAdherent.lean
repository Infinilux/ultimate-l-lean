import UltimateL_WoodinGHSlotBounds

/-! The lexicographic limit in the product of the table and
ordinal-sequence spaces has OD first coordinate. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetBijectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

    (ne : ∃ F t, Rd_entry_d F t W) (ow : Od_d W) (on' : Od_d N) (oh : Od_d H)

def GhAdherent (w W N F t : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∃ G u, Rd_entry_d G u W ∧ GhPrefixSlots (M := M) N n F G ∧ GhAgree n t u

include hw idx enum ob op bij ok ne ow on' oh in
set_option maxHeartbeats 850000 in
theorem gh_adherent_od :
    ∃ F t, Od_d F ∧ Fn0_d I D F ∧ Fn0_d w p t ∧ GhAdherent (M := M) w W N F t := by
  obtain ⟨F,od,ff,read⟩ := gh_optimal_table Z hw idx enum ob op bij ok ne ow on' oh
  obtain ⟨t,tf,rank⟩ := gh_optimal_ranks Z hw ob op ok ne (gh_lookup Z idx enum) bij.1
  refine ⟨F,t,od,ff,tf,?_⟩
  intro n nw
  obtain ⟨m,mw,bnd⟩ := gh_prefix_bound Z hw idx enum n nw
  obtain ⟨l,lw,ml,nl⟩ := gh_max_nat Z (hw.isOrdinal K) mw nw
  obtain ⟨G,u,h⟩ := gh_optimal_stages Z hw (gh_lookup Z idx enum) ob op bij.1 ok ne l lw
  obtain ⟨gf,uf⟩ := ok G u h.1
  refine ⟨G,u,h.1,?_,?_⟩
  · intro i hi s is' v U vs
    have transfer (vi : M.mem v I) {V} (gv : Rd_entry_d v V G) : Rd_entry_d v V F := by
      obtain ⟨j,jm,jv⟩ := bnd i hi s is' v vi vs
      exact (read v V).mpr ⟨vi,l,lw,j,ml j jm,jv,G,u,h,gv⟩
    constructor
    · intro vu
      have vi := (ff.bound_l vu).1
      obtain ⟨V,_,gv⟩ := gf.2.1 v vi
      have eq := (fn0_function_l K ff).1.2 _ _ _ (transfer vi gv) vu
      exact eq ▸ gv
    · intro vu
      exact transfer (gf.bound_l vu).1 vu
  · intro i hi a
    have transfer {b} (ib : Rd_entry_d i b u) : Rd_entry_d i b t :=
      (rank i b).mpr ⟨(uf.bound_l ib).1,l,lw,nl i hi,G,u,h,ib⟩
    refine ⟨?_,transfer⟩
    intro ia
    obtain ⟨b,_,ib⟩ := uf.2.1 i (tf.bound_l ia).1
    exact (fn0_function_l K tf).1.2 _ _ _ (transfer ib) ia ▸ ib

include hw enum in
theorem gh_slot_of_word {n s : M.Domain} (nw : M.mem n w) (sf : Fn0_d n w s) :
    ∃ m, M.mem m w ∧ ∀ F G, GhPrefixSlots (M := M) N m F G → GhAgrees (M := M) s F G := by
  obtain ⟨i,iw,is'⟩ := enum.2.2.2 n s nw sf
  obtain ⟨j,ij,jw⟩ := hw.1.2 i iw
  exact ⟨j,jw,fun _ _ h => h i ij.predecessor_mem s is'⟩

theorem gh_slots_down (ij : M.MemberSubset i j) (h : GhPrefixSlots (M := M) N j F G) :
    GhPrefixSlots (M := M) N i F G := fun k ki => h k (ij k ki)

#print axioms gh_adherent_od
#print axioms gh_slot_of_word
#print axioms gh_slots_down
end UltimateL.Intro.RankMarker
