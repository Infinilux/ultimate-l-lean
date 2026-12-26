import UltimateL_WoodinGHOrdinalGraph
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

/- Initial segments of a surjective prewellordering in the same
ready carrier. The index b may equal the external length; the latter
need not itself be in the carrier. -/
variable (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y))
    (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d (M:=M) S β U)
    (height : ∀ i, M.mem i β ↔ M.mem i U ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β U) (db : M.mem d β)
    (jq : Relative.Ja_value_d S d Q) (wq : M.mem W Q) (rq : M.mem R Q)

include ord fn onto cmp tr lim lev height cross db jq wq rq in
theorem gh_sliding_plate_step (ab : M.mem a β) (sub : M.MemberSubset a η)
    (old : ∀ j, M.mem j a → GhOrdinalPlate (M:=M) S Q R F j) :
    GhOrdinalPlate (M:=M) S Q R F a ∧ ∃ G, M.mem G U ∧ GhPrefixReads (M:=M) R F G a := by
  have tq := ja_transitive_l S P₀ tr jq
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨h,hb,hh⟩ := gh_nested_height_ready Z tq lim lev tu height cross
    (ja_mem_l S P₀ db jq lev.2) ab
  have oa := lim.1.mem ab
  obtain ⟨lh,ah⟩ := gh_nested_height_lim Z tq oa hh
  have od := lim.1.mem db
  have dh := gh_nested_height_base Z tq od (ja_ordinal_subset_l P₀ tr od jq) oa hh
  obtain ⟨D,jd⟩ := ja_value_exists_l S P₀ h
  obtain ⟨c,ch⟩ := KP.exists_successor K h
  obtain ⟨C,jc⟩ := ja_value_exists_l S P₀ c
  have dc := ja_mem_l S P₀ ch.predecessor_mem jd jc
  have tc := ja_transitive_l S P₀ tr jc
  have rc := (gh_nested_successor Z lh.1 ch jc).1
  have td := ja_transitive_l S P₀ tr jd
  have rd := plain_jensen_limit_rud Z lh ⟨lh.1,jd⟩
  have wd := ja_mono_l S P₀ (lh.1.transitive d dh) jq jd W wq
  have ad := ja_ordinal_subset_l P₀ tr lh.1 jd a ah
  obtain ⟨G,gc,read⟩ := gh_ordinal_prefix_step Z ord fn onto cmp oa sub dc tc rc td rd
    (ja_mono_l S P₀ (lh.1.transitive d dh) jq jd R rq) wd ad
    (fun j ja => gh_ordinal_plate_below Z tq oa ja hh jd (old j ja))
  have cb := Pmax.Prep.succ_mem_limit_l Z lim hb ch
  exact ⟨⟨h,c,C,hh,ch,jc,G,gc,read⟩,G,ja_mono_l S P₀ (lim.1.transitive c cb) jc lev.2 G gc,read⟩

include ord fn onto cmp tr lim lev height cross in
theorem gh_sliding_prefix_inside (ru : M.mem R U) (wu : M.mem W U) (bb : M.mem b β) (sub : M.MemberSubset b η) :
    ∃ G, M.mem G U ∧ GhPrefixReads (M:=M) R F G b := by
  obtain ⟨e,eb,C,jc,wc⟩ := (ja_limit_l S P₀ lim lev.2 W).mp wu
  obtain ⟨i,ib,D,jd,rd⟩ := (ja_limit_l S P₀ lim lev.2 R).mp ru
  obtain ⟨d,db,ed,id,Q,jq,_⟩ := gh_nested_larger Z lim tr eb ib
  have wq := ja_mono_l S P₀ ((lim.1.mem db).transitive e ed) jc jq W wc
  have rq := ja_mono_l S P₀ ((lim.1.mem db).transitive i id) jd jq R rd
  have lift := fun {a} (ab : M.mem a β) (sa : M.MemberSubset a η) =>
    gh_sliding_plate_step Z ord fn onto cmp tr lim lev height cross db jq wq rq ab sa
  refine (lift bb sub ?_).2
  intro j jb
  obtainₛ V,cut := ⟪i ∈ b | ¬ GhOrdinalPlate(S,Q,R,F,i)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨i,iv,first⟩ := KP.mem_minimal_exists_d K ⟨j,(cut j).mpr ⟨jb,no⟩⟩
  obtain ⟨ib,miss⟩ := (cut i).mp iv
  apply miss
  refine (lift (lim.1.transitive b bb i ib) (ord.transitive i (sub i ib)) ?_).1
  exact fun k ki => Classical.byContradiction fun h =>
    first k ((cut k).mpr ⟨(lim.1.mem bb).transitive i ib k ki,h⟩) ki

#print axioms gh_sliding_plate_step
#print axioms gh_sliding_prefix_inside
end UltimateL.Intro.RankMarker


