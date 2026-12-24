import UltimateL_WoodinGHNestedRun
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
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

include Z in
theorem gh_nested_target_down (ob : M.IsOrdinal b) (oz : M.IsOrdinal z)
    (ib : M.mem i b) (target : GhNestedTarget (M:=M) S b z) :
    GhNestedTarget (M:=M) S i z := by
  obtain ⟨bz,B,jb,ord,all⟩ := target
  obtain ⟨I,ji⟩ := ja_value_exists_l S P₀ i
  have sub := ja_mono_l S P₀ (ob.transitive i ib) ji jb
  refine ⟨oz.transitive b bz i ib,I,ji,fun x xi => ord x (sub x xi),fun j ji' => ?_⟩
  obtain ⟨D,jd,fit⟩ := all j (ob.transitive i ib j ji')
  exact ⟨D,jd,fun T ti => fit T (sub T ti)⟩

variable (hw : M.IsOmega w) (dc : Dc_d J w) (tr : M.TransitiveSet S)
    (lim : M.IsLimitOrdinal β) (wk : M.mem w β) (ak : M.mem a β)
    (lev : Ja_d (M:=M) S β C) (ord : ∀ i, M.mem i β ↔ M.mem i C ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β C)

include Z hw dc tr lim wk ak lev ord cross in
theorem gh_nested_chain :
    ∃ A, M.CardinalLessOrEqual J A w ∧ (∃ i, M.mem i A) ∧
      ∀ b, M.mem b A → M.mem b β ∧ M.mem w b ∧ M.mem a b ∧
        ∃ z, M.mem z A ∧ GhNestedTarget (M:=M) S b z := by
  obtainₛ V,dom := ⟪b ∈ β | w ∈ b ∧ a ∈ b⟫
  obtainₛ G,_rel,gr := ⟪i,j ∈ V | GhNestedTarget(S,i,j)⟫ using J
  obtain ⟨b,bk,wb,ab,_⟩ := gh_nested_larger Z lim tr wk ak
  have serial (i : M.Domain) (iv : M.mem i V) : ∃ j, M.mem j V ∧ Rd_entry_d i j G := by
    obtain ⟨ik,wi,ai⟩ := (dom i).mp iv
    obtain ⟨j,jk,target⟩ := gh_nested_target Z hw tr lim wi ik lev ord cross
    have o := lim.1.mem jk
    have jv := (dom j).mpr ⟨jk,o.transitive i target.1 w wi,o.transitive i target.1 a ai⟩
    exact ⟨j,jv,(gr i j).mpr ⟨iv,jv,target⟩⟩
  obtain ⟨L,lf,_,step⟩ := dc V G b ((dom b).mpr ⟨bk,wb,ab⟩) serial
  obtainₛ A,range := ⟪ranₛ(L)⟫ via lf
  have small : M.CardinalLessOrEqual J A w :=
    ZF.ordinal_image_bound_l J Z (hw.isOrdinal K) (ZF.exists_inclusionInjection Z J (fun _ => id))
      ⟨lf.1, lf.2.1, fun i hi => (lf.2.2 i hi).imp fun r e => ⟨(range r).mpr ⟨i,e.2⟩,e.2⟩⟩
      (fun r hr => ((range r).mp hr).imp fun _ e => ⟨lf.input_mem_of_pairMember e,e⟩)
  obtain ⟨m,mw⟩ := (hw.isLimitOrdinal K).2.1
  obtain ⟨y,_,my⟩ := lf.2.2 m mw
  refine ⟨A,small,⟨y,(range y).mpr ⟨m,my⟩⟩,fun i ia => ?_⟩
  obtain ⟨n,ni⟩ := (range i).mp ia
  obtain ⟨ik,wi,ai⟩ := (dom i).mp (lf.output_mem_of_pairMember ni)
  obtain ⟨q,qn,qw⟩ := hw.1.2 n (lf.input_mem_of_pairMember ni)
  obtain ⟨j,_,qj⟩ := lf.2.2 q qw
  exact ⟨ik,wi,ai,j,(range j).mpr ⟨q,qj⟩,((gr i j).mp (step n q i j qn ni qj)).2.2⟩

/- The chain lives in the original ambient structure. Its supremum needs
no choice in the Jensen carrier. If the supremum reaches the very top,
it witnesses countable cofinality there, rather than generating an
unjustified smaller level. -/
include Z hw dc tr lim wk ak lev ord cross in
set_option maxHeartbeats 1200000 in
theorem gh_nested_limit :
    ∃ γ, (γ = β ∨ M.mem γ β) ∧ M.IsCofinality J w γ ∧ M.mem w γ ∧ M.mem a γ ∧
      M.IsLimitOrdinal γ ∧ ∀ i, M.mem i γ →
        ∃ z, M.mem z γ ∧ GhNestedTarget (M:=M) S i z := by
  obtain ⟨A,small,⟨b,ba⟩,step⟩ := gh_nested_chain Z hw dc tr lim wk ak lev ord cross
  obtainₛ γ,un := ⟪⋃(A)⟫
  have oa x (xa : M.mem x A) := lim.1.mem (step x xa).1
  have og : M.IsOrdinal γ := KP.ordinal_of_transitive_l K (fun k kg j jk => by
    obtain ⟨u,ua,ku⟩ := (un k).mp kg
    exact (un j).mpr ⟨u,ua,(oa u ua).transitive k ku j jk⟩) (fun k kg => by
    obtain ⟨u,ua,ku⟩ := (un k).mp kg
    exact (oa u ua).mem ku)
  have sub : M.MemberSubset A γ := by
    intro i ia
    obtain ⟨z,za,target⟩ := (step i ia).2.2.2
    exact (un i).mpr ⟨z,za,target.1⟩
  have ag := (un a).mpr ⟨b,ba,(step b ba).2.2.1⟩
  have wg := (un w).mpr ⟨b,ba,(step b ba).2.1⟩
  have gl : M.IsLimitOrdinal γ := ⟨og,⟨a,ag⟩,by
    intro x xg
    obtain ⟨u,ua,xu⟩ := (un x).mp xg
    exact ⟨u,sub _ ua,xu⟩⟩
  have cf : M.IsCofinality J w γ := (ZF.cf_omega_countable_l J Z hw).mpr ⟨A,⟨gl,sub,un⟩,small⟩
  have less : γ = β ∨ M.mem γ β := by
    rcases KP.ordinal_trichotomy_l K og lim.1 with same|lt|gt
    · exact .inl same
    · exact .inr lt
    obtain ⟨u,ua,bu⟩ := (un β).mp gt
    exact (KP.mem_irrefl_d K β (lim.1.transitive u (step u ua).1 β bu)).elim
  refine ⟨γ,less,cf,wg,ag,gl,fun i ig => ?_⟩
  obtain ⟨u,ua,iu⟩ := (un i).mp ig
  obtain ⟨z,za,target⟩ := (step u ua).2.2.2
  exact ⟨z,sub _ za,gh_nested_target_down Z (oa u ua) (oa z za) iu target⟩

#print axioms gh_nested_target_down
#print axioms gh_nested_chain
#print axioms gh_nested_limit
end UltimateL.Intro.RankMarker
