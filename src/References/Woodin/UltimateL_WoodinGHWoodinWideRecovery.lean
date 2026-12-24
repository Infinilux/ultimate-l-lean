import UltimateL_WoodinGHWoodinWideCylinder

/-! The local real and its actual filter generate the same inner extensions.
We prove the stronger full-image test directly: any transitive inner
image carrying the two ground tables and all ordinals contains the
point exactly when it contains its point-filter. The backward direction
literally unions the finite prefixes selected by the cylinder labels. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhWideFilter / ghWideFilter_m (w S B L x F) in M using Z, K, Z.1, J :=
  ⟪∀ q, q ∈ F ↔ q ∈ B ∧ GhWideAt(w,S,L,q,x)⟫

theorem gh_woodin_local_point_filter (w S B L x : M.Domain) :
    ∃ F, GhWideFilter Z w S B L x F := by
  obtainₛ F,read := ⟪q ∈ B | GhWideAt(w,S,L,q,x)⟫ using J
  exact ⟨F,read⟩

private theorem prefix_cover {w S x r : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w S) (xf : M.IsSetFunctionFromTo J x w w) (rx : M.mem r x) :
    ∃ s, M.mem s S ∧ M.MemberSubset s x ∧ M.mem r s := by
  obtain ⟨a,b,kp⟩ := xf.1.1 r rx
  have val : Rd_entry_d a b x := ⟨r,kp,rx⟩
  obtain ⟨n,succ,nw⟩ := hw.1.2 a (xf.input_mem_of_pairMember val)
  obtain ⟨s,fn,cut,_⟩ := ds_prefix_l J Z hw xf nw
  obtain ⟨t,pr,ts⟩ := (cut.2 a b).mpr ⟨succ.predecessor_mem,val⟩
  exact ⟨s,(space s).mpr ⟨n,nw,fn⟩,(ds_restrict_iff_l J fn xf.1).mp cut,J.unique pr kp ▸ ts⟩

theorem gh_woodin_local_point_iff_filter {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (ontoOrd : ∀ o, M.IsOrdinal o → ∃ a, e.map a = o)
    {v A B L C : N.Domain} {p σ x F : M.Domain} (hv : N.IsOmega v)
    (space : Fseq_space_d J (e.map v) (e.map v) (e.map A))
    (labels : GhWideTraceLabels Z (e.map v) (e.map A) p σ (e.map B))
    (reps : GhWideTraceReps Z p (e.map B) (e.map L))
    (fn : M.IsSetFunctionFromTo J (e.map C) (e.map A) (e.map B))
    (cyl : GhWideCylinderTable Z (e.map v) (e.map A) σ (e.map B) (e.map L) (e.map C))
    (xs : M.mem x σ) (xf : M.IsSetFunctionFromTo J x (e.map v) (e.map v))
    (filter : GhWideFilter Z (e.map v) (e.map A) (e.map B) (e.map L) x F) :
    (∃ a : N.Domain, e.map a = x) ↔ ∃ G : N.Domain, e.map G = F := by
  let K' := ZF.modelsKP W
  let I := kp_pair_l K'
  have hw := image_omega_kp_l e.map e.inj e.full W K hv
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K') Z.1
  have pull := @image_entry_pull_l N M K' Z.1 e.map e.inj e.full
  constructor
  · rintro ⟨a,rfl⟩
    have valid {q d : N.Domain} (qd : Rd_entry_d q d L) : GhWideCode W v A d := by
      obtain ⟨qb,desc⟩ := (reps.2 _ _).mp ((ent q d L).mp qd)
      obtain ⟨Y,hy⟩ := (labels _).mp qb
      obtain ⟨u,qu,_,ok,_⟩ := hy.1
      have eq := ob_eval_unique_l J Z qu desc
      exact (gh_wide_code_absolute Z W e hv hw ontoOrd).mpr (eq ▸ ok)
    have read q : GhWideAt W v A L q a ↔ GhWideAt Z (e.map v) (e.map A) (e.map L) (e.map q) (e.map a) := by
      constructor
      · rintro ⟨d,qd,hit⟩
        exact ⟨e.map d,(ent q d L).mp qd,(gh_wide_read_absolute Z W e hv hw (valid qd)).mp hit⟩
      · rintro ⟨d,qd,hit⟩
        obtain ⟨q',b,qb,eq,rfl⟩ := pull qd
        exact ⟨b,e.inj eq ▸ qb,(gh_wide_read_absolute Z W e hv hw (valid qb)).mpr hit⟩
    obtainₛ G,rd := ⟪q ∈ B | GhWideAt(v,A,L,q,a)⟫ using I
    refine ⟨G,Z.1.eq_of_same_members _ _ fun q => ?_⟩
    constructor
    · intro qg
      obtain ⟨b,bg,rfl⟩ := (e.full G q).mp qg
      obtain ⟨bb,yes⟩ := (rd b).mp bg
      exact (filter _).mpr ⟨e.mem.mpr bb,(read b).mp yes⟩
    · intro qf
      obtain ⟨qb,yes⟩ := (filter q).mp qf
      obtain ⟨b,bb,rfl⟩ := (e.full B q).mp qb
      exact e.mem.mpr ((rd b).mpr ⟨bb,(read b).mpr yes⟩)
  · rintro ⟨G,rfl⟩
    obtainₛ H,h := ⟪s ∈ A | ∃ q ∈ G, rd_entry0_sat_l(s,q,C)⟫ using I
    obtainₛ a,un := ⟪⋃H⟫
    have hit s : N.mem s H ↔ N.mem s A ∧ M.MemberSubset (e.map s) x := by
      refine (h s).trans (and_congr_right fun sa => ⟨?_,?_⟩)
      · rintro ⟨q,qg,sq⟩
        have row := (cyl.2 _ _).mp ((ent s q C).mp sq)
        exact (row.2.2 x xs).mp ((filter (e.map q)).mp (e.mem.mpr qg)).2
      · intro sx
        obtain ⟨q,qb,sq⟩ := fn.2.2 (e.map s) (e.mem.mpr sa)
        obtain ⟨b,_,rfl⟩ := (e.full B q).mp qb
        have row := (cyl.2 _ _).mp sq
        exact ⟨b,e.mem.mp ((filter _).mpr ⟨qb,(row.2.2 x xs).mpr sx⟩),(ent s b C).mpr sq⟩
    refine ⟨a,Z.1.eq_of_same_members _ _ fun r => ⟨?_,?_⟩⟩
    · intro ra
      obtain ⟨k,ka,rfl⟩ := (e.full a r).mp ra
      obtain ⟨s,sh,ks⟩ := (un k).mp ka
      exact ((hit s).mp sh).2 _ (e.mem.mpr ks)
    · intro rx
      obtain ⟨s,sa,sx,rs⟩ := prefix_cover Z hw space xf rx
      obtain ⟨t,ta,rfl⟩ := (e.full A s).mp sa
      obtain ⟨b,bt,rfl⟩ := (e.full t r).mp rs
      exact e.mem.mpr ((un b).mpr ⟨t,(hit t).mpr ⟨ta,sx⟩,bt⟩)

#print axioms gh_woodin_local_point_filter
#print axioms gh_woodin_local_point_iff_filter
end UltimateL.Intro.RankMarker
