import UltimateL_RQWordRanks

/-! # Thread completeness on finite powers is exactly the Steel branch test -/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w P Y p Q S G R T L J : M.Domain}

variable {k l f g h j μ ν θ : M.Domain}

include Z in
theorem restrict_drop (tag : TaggedPrefix (M := M) w P Y p) (fp : Fn0_d Y Y p)
    (hk : M.mem k w) (hl : M.mem l w) (succ : M.SuccessorOf l k)
    (lift : LiftRow (M := M) P Y l μ ν)
    (fg : SameAt (M := M) P k f g) (hj : SameAt (M := M) P l h j)
    (gg : Fn0_d Y θ g) (jj : Fn0_d Y θ j) (drop : Drops (M := M) ν p g j) :
    ∃ B, M.mem B μ ∧ ∀ v, M.mem v B → Rq_drop_at_d k P θ f h v := by
  obtain ⟨X,words,r⟩ := lift
  obtain ⟨A,ha,lower⟩ := drop
  obtain ⟨_,B,hb,law⟩ := (r A).mp ha
  refine ⟨B,hb,?_⟩
  intro v hv
  obtain ⟨vx,b,ba,bv⟩ := (law v).mp hv
  have fv := (words v).mp vx
  obtain ⟨u,cut⟩ := ZF.exists_restriction Z I v k
  have vf := fn0_function_l K fv
  have uf := cut.isSetFunctionFromTo vf (fun i hi => (succ i).mpr (.inl hi))
  have fu := fn0_of_function_l K uf
  have uv := (ds_restrict_iff_l I uf vf.1).mp cut
  obtain ⟨a,au⟩ := I.total k u
  obtain ⟨a',α,β,step,ag,bj,lt⟩ := lower b ba
  have eq := unique_edge fp step (prefix_edge tag hk hl succ fu fv uv au bv)
  subst a'
  exact ⟨u,fu,uv,α,(gg.bound_l ag).2,β,(jj.bound_l bj).2,
    (fg u a fu au α).mpr ag,(hj v b fv bv β).mpr bj,lt⟩

include Z in
theorem extend_drop {X B : M.Domain}
    (tag : TaggedPrefix (M := M) w P Y p)
    (hk : M.mem k w) (hl : M.mem l w) (succ : M.SuccessorOf l k)
    (lift : LiftRow (M := M) P Y l μ ν)
    (words : Rq_words_d l P X) (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (fg : SameAt (M := M) P k f g) (hj : SameAt (M := M) P l h j)
    (hb : M.mem B μ) (drop : ∀ v, M.mem v B → Rq_drop_at_d k P θ f h v) :
    Drops (M := M) ν p g j := by
  obtain ⟨A,ha,read⟩ := lift.image Z tag hl words u hb
  refine ⟨A,ha,?_⟩
  intro b hba
  obtain ⟨v,hv,bv⟩ := read b hba
  obtain ⟨s,fs,sv,α,_,β,_,sa,vb,lt⟩ := drop v hv
  obtain ⟨a,as'⟩ := I.total k s
  have fv := (words v).mp (u.1.1 _ hb _ hv)
  exact ⟨a,α,β,prefix_edge tag hk hl succ fs fv sv as' bv,
    (fg s a fs as' α).mp sa,(hj v b fv bv β).mp vb,lt⟩

variable {A x N : M.Domain} {d : RQNodeData (M := M) w R A T}
    {m : InternalLabelMaps (M := M) d} (tw : InternalRealTower (M := M) d m x)

include Z in
theorem label_inj {i : M.Domain}
    (ki : Rd_entry_d (M := M) k i tw.labelTower)
    (li : Rd_entry_d (M := M) l i tw.labelTower) : k = l := by
  obtain ⟨s,ks,si⟩ := (tw.labelTower_spec _ _).mp ki
  obtain ⟨t,lt,ti⟩ := (tw.labelTower_spec _ _).mp li
  obtain ⟨_,fq⟩ := d.labels.1
  obtain rfl := unique_edge fq ((m.label_spec _ _).mp si).2 ((m.label_spec _ _).mp ti).2
  exact ((tw.prefix_spec _ _).mp ks).2.1.domain_eq_l Z.1 ((tw.prefix_spec _ _).mp lt).2.1

variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C

/-- Fix any real and the actual tower of measures on word spaces along
that real. The only compatibility needed with the labelled graph is the
row-wise image equation. -/
theorem thread_iff_no_bad (real : Baire_d (kp_pair_l (ZF.modelsKP ZC)) w R)
    (hx : M.mem x R) (tag : TaggedPrefix (M := M) w P d.X d.p)
    (tower : Rq_measure_tower_d w P S N)
    (link : ∀ k i μ ν, Rd_entry_d k i tw.labelTower → Rd_entry_d k μ N →
      Rd_entry_d i ν d.G → LiftRow (M := M) P d.X k μ ν) :
    Rq_thread_complete_d w P N ↔ ¬ BadBranch (M := M) w d.X d.Q d.p d.G x := by
  let Z := ZC
  let I := kp_pair_l (ZF.modelsKP Z)
  constructor
  · rintro complete ⟨θ,B,J,_,fj,all,drop⟩
    obtain ⟨D,F,ff,read⟩ := restrict_table C tag tw.labelTowerFn fj all
    have desc : Rq_desc_reps_d w P θ N D F := by
      refine ⟨ff,?_,?_⟩
      · intro k f kf
        obtain ⟨_,_,X,_,_,words,fn,_⟩ := read k f kf
        exact ⟨X,words,fn⟩
      intro k l f h succ kf lh
      obtain ⟨i,g,_,ki,ig,_,_,fg⟩ := read k f kf
      obtain ⟨r,j,_,lr,rj,_,_,hj⟩ := read l h lh
      have hi := (tw.labelTowerFn.bound_l ki).2
      have hr := (tw.labelTowerFn.bound_l lr).2
      have hl := (ff.bound_l lh).1
      have step := tw.labelTower_step Z real hx hl
        (fun a => (succ a).trans (or_congr Iff.rfl
          ⟨Z.1.eq_of_same_members a k,fun e => e ▸ fun _ => Iff.rfl⟩)) ki lr
      obtain ⟨μ,_,lm⟩ := tower.function.2.1 l hl
      obtain ⟨ν,_,rn⟩ := d.measureGraph.2.1 r hr
      exact ⟨μ,by
        obtain ⟨B,hb,law⟩ := restrict_drop Z tag d.projection (ff.bound_l kf).1 hl succ
          (link _ _ _ _ lr lm rn) fg hj (all i hi g ig) (all r hr j rj)
          (drop i hi r hr step g j ν ig rj rn)
        exact ⟨B,lm,hb,law⟩⟩
    exact desc.not_complete_l Z C real.1 tower complete
  · intro no
    obtain ⟨H,words⟩ := ZF.fseq_space_exists_l I Z real.1 P
    obtain ⟨θ,hart⟩ := ZF.exists_hartogsNumber Z I H
    apply (rq_thread_complete_iff_no_desc_reps Z C real.1 words hart.1
      (hart.not_cardinalLessOrEqual (ZF.modelsKP Z)) tower).mpr
    rintro ⟨B,F,desc⟩
    obtain ⟨D,J,fj,ext⟩ := extend_table C real.1 tag tw.labelTowerFn
      (fun _ _ _ => label_inj Z tw) desc
    refine no ⟨θ,D,J,hart.1,fj,fun i _ g e => (ext i g e).1,?_⟩
    intro i _ r _ step g j ν ig rj rn
    obtain ⟨k,l,hk,hl,succ,ki,lr⟩ := step_implies_labelTower_succ Z real.1 tw step
    obtain ⟨f,_,kf⟩ := desc.function.2.1 k hk
    obtain ⟨h,_,lh⟩ := desc.function.2.1 l hl
    obtain ⟨μ,E,lm,he,lower⟩ := desc.drop k l f h succ kf lh
    obtain ⟨X,ws,u,_⟩ := tower.measures l μ lm
    exact extend_drop Z tag hk hl succ (link _ _ _ _ lr lm rn) ws u
      ((ext i g ig).2 k f ki kf) ((ext r j rj).2 l h lr lh) he lower

end UltimateL.Sealing.Measure.Word
