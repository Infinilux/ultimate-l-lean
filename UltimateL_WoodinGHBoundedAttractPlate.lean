import UltimateL_WoodinGHBoundedAttractRow

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {l c η V : M.Domain}

/- The old plate bound works without a preassigned rank table.
The new step is decided entirely by histories in the earlier layer. -/
set_predicate GhAttractPlate / ghAttractPlate_m (S Q R W V i) in M using K,Z.1 :=
  ⟪∃ h c C, GhNestedHeight(Q,i,h) ∧ KP.succ0_sat_l(c,h) ∧
    Relative.ja_value_sat_l(S,c,C) ∧ ∃ G ∈ C, GhAttractRows(R,W,V,G,i)⟫

include Z in
theorem gh_attract_plate_below (tq : M.TransitiveSet Q) (oa : M.IsOrdinal a)
    (ja : M.mem j a) (height : GhNestedHeight (M:=M) Q a h)
    (jd : Relative.Ja_value_d S h D) (old : GhAttractPlate (M:=M) S Q R W V j) :
    ∃ G, M.mem G D ∧ GhAttractRows (M:=M) R W V G j := by
  obtain ⟨l,c,C,hl,cl,jc,G,gc,read⟩ := old
  have lim := (gh_nested_height_lim Z tq oa height).1
  have lh := gh_nested_height_strict Z tq oa ja hl height
  have ch := Pmax.Prep.succ_mem_limit_l Z lim lh cl
  exact ⟨G,ja_mono_l S P₀ (lim.1.transitive c ch) jc jd G gc,read⟩

variable (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d (M:=M) S β U)
    (height : ∀ i, M.mem i β ↔ M.mem i U ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β U) (db : M.mem d β)
    (jq : Relative.Ja_value_d S d Q) (wq : M.mem W Q) (vq : M.mem V Q) (rq : M.mem R Q)

include Z tr lim lev height cross db jq wq vq rq in
theorem gh_attract_plate_step (ab : M.mem a β)
    (old : ∀ j, M.mem j a → GhAttractPlate (M:=M) S Q R W V j) :
    GhAttractPlate (M:=M) S Q R W V a ∧ ∃ G, M.mem G U ∧ GhAttractRows (M:=M) R W V G a := by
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
  obtain ⟨G,gc,read⟩ := gh_attract_prefix_step Z oa dc tc rc td rd
    (ja_mono_l S P₀ (lh.1.transitive d dh) jq jd R rq) wd
    (ja_mono_l S P₀ (lh.1.transitive d dh) jq jd V vq) ad
    (fun j ja => gh_attract_plate_below Z tq oa ja hh jd (old j ja))
  have cb := Pmax.Prep.succ_mem_limit_l Z lim hb ch
  exact ⟨⟨h,c,C,hh,ch,jc,G,gc,read⟩,G,ja_mono_l S P₀ (lim.1.transitive c cb) jc lev.2 G gc,read⟩

include Z tr lim lev height cross in
theorem gh_attract_prefix_inside (ru : M.mem R U) (wu : M.mem W U) (vu : M.mem V U) (bb : M.mem b β) :
    ∃ G, M.mem G U ∧ GhAttractRows (M:=M) R W V G b := by
  obtain ⟨e,eb,C,jc,wc⟩ := (ja_limit_l S P₀ lim lev.2 W).mp wu
  obtain ⟨i,ib,D,jd,rd⟩ := (ja_limit_l S P₀ lim lev.2 R).mp ru
  obtain ⟨a,ab,L,jl,vl⟩ := (ja_limit_l S P₀ lim lev.2 V).mp vu
  obtain ⟨k,kb,ek,ik,_⟩ := gh_nested_larger Z lim tr eb ib
  obtain ⟨d,db,kd,ad,Q,jq,_⟩ := gh_nested_larger Z lim tr kb ab
  have ed := (lim.1.mem db).transitive k kd e ek
  have id := (lim.1.mem db).transitive k kd i ik
  have vq := ja_mono_l S P₀ ((lim.1.mem db).transitive a ad) jl jq V vl
  have wq := ja_mono_l S P₀ ((lim.1.mem db).transitive e ed) jc jq W wc
  have rq := ja_mono_l S P₀ ((lim.1.mem db).transitive i id) jd jq R rd
  have lift := fun {a} (ab : M.mem a β) =>
    gh_attract_plate_step Z tr lim lev height cross db jq wq vq rq ab
  refine (lift bb ?_).2
  intro j jb
  obtainₛ T,cut := ⟪i ∈ b | ¬ GhAttractPlate(S,Q,R,W,V,i)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨i,iv,first⟩ := KP.mem_minimal_exists_d K ⟨j,(cut j).mpr ⟨jb,no⟩⟩
  obtain ⟨ib,miss⟩ := (cut i).mp iv
  apply miss
  refine (lift (lim.1.transitive b bb i ib) ?_).1
  exact fun k ki => Classical.byContradiction fun h =>
    first k ((cut k).mpr ⟨(lim.1.mem bb).transitive i ib k ki,h⟩) ki

#print axioms gh_attract_plate_step
#print axioms gh_attract_prefix_inside
end UltimateL.Intro.RankMarker



