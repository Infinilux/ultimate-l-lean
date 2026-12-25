import UltimateL_WoodinIssue30CommonPlate
/-!
# Issue 30: finite transport from a genuine elementary image

We only ask the comparison universe to contain the restriction
of the small map to ordinal letters in a transitive support
containing naturals and nodes. No size restriction on the tree,
ambient lift on reals, order comparison, or action on infinite
witnesses is assumed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


include Z in
theorem issue30_support_exists (w S : M.Domain) :
    ∃ X, M.TransitiveSet X ∧ M.MemberSubset w X ∧ M.MemberSubset S X := by
  obtainₛ D, union := ⟪w ∪ S⟫
  obtain ⟨X,tr,dx,_⟩ := KPi.tc_exists_l (ZF.models_kpi_l Z) D
  exact ⟨X,tr,fun i iw => tr D dx i ((union i).mpr (.inl iw)),
    fun a as' => tr D dx a ((union a).mpr (.inr as'))⟩

private theorem issue30_support_pair {X p a b : M.Domain}
    (tr : M.TransitiveSet X) (px : M.mem p X) (pair : KPair_d M p a b) :
    M.mem a X ∧ M.mem b X := by
  obtain ⟨_,t,_,ab,st⟩ := pair
  have tx := tr p px t ((st t).mpr (.inr rfl))
  exact ⟨tr t tx a ((ab a).mpr (.inl rfl)),tr t tx b ((ab b).mpr (.inr rfl))⟩

theorem issue30_support_letter {X t x r A R F i α : M.Domain}
    (tr : M.TransitiveSet X) (tx : M.mem t X)
    (pack : Issue30Pack (M:=M) t x r A R F)
    (edge : Entry_d M i α r) : M.mem α X := by
  obtain ⟨b,_,_,p,q,_⟩ := pack
  have bx := (issue30_support_pair tr tx p).2
  have rx := (issue30_support_pair tr bx q).1
  obtain ⟨c,code,cr⟩ := edge
  exact (issue30_support_pair tr (tr r rx c cr) code).2

variable {V N : Structure.{0}} (ZV : V.Models ZF) (ZN : N.Models ZF)
  (u : FullMap M N) (v : FullMap V N) {j : M.Domain → V.Domain} (el : Elementary j)
include el Z ZV

theorem issue30_elem_pack {t x r A R F : M.Domain} (pack : Issue30Pack (M:=M) t x r A R F) :
    Issue30Pack (M:=V) (j t) (j x) (j r) (j A) (j R) (j F) := by
  let ρ : Env M 6 := ⟨fun i => [t,x,r,A,R,F].get i,fun _ => t⟩
  apply (issue30Pack_sat_l ZV.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5)).mp
  apply (el _ (issue30Pack_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ).mp
  exact (issue30Pack_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5)).mpr pack

theorem issue30_elem_typed {w S : M.Domain} (typed : Issue30Typed Z w S) :
    Issue30Typed ZV (j w) (j S) := by
  let ρ : Env M 2 := ⟨fun i => [w,S].get i,fun _ => w⟩
  apply (issue30Typed_sat_l ZV (image_env_l j ρ) (.bound 0) (.bound 1)).mp
  apply (el _ (issue30Typed_m_freeClosed _ _ rfl rfl) ρ).mp
  exact (issue30Typed_sat_l Z ρ (.bound 0) (.bound 1)).mpr typed

include ZN in
set_option maxHeartbeats 2400000 in
theorem issue30_lift_of_elementary {w S X : M.Domain} {J : N.Domain}
    (hw : M.IsOmega w) (typed : Issue30Typed Z w S)
    (tr : M.TransitiveSet X) (wx : M.MemberSubset w X) (sx : M.MemberSubset S X)
    (fn : Structure.IsSetFunction (kp_pair_l (ZF.modelsKP ZN)) J)
    (represented : ∀ α, M.mem α X → M.IsOrdinal α → Entry_d N (u.map α) (v.map (j α)) J) :
    Issue30LetterLift ZN (u.map w) (u.map S) (v.map (j S)) J (v.map (j X)) := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have same := issue30_common_naturals Z ZV ZN u v el hw fn
    (fun i iw => represented i (wx i iw) (ow.mem iw))
  refine ⟨fn,?_⟩
  intro t ts n nw x r A R F pack width
  obtain ⟨a,as',rfl⟩ := (u.full _ _).mp ts
  obtain ⟨m,mw,rfl⟩ := (u.full _ _).mp nw
  obtain ⟨d,p,B,T,D,old,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN u pack
  obtain ⟨fd,_,_,ord,plate⟩ := typed a as' m mw d p B T D old (issue30_width_pull Z ZN u width)
  have sub := ow.transitive m mw
  have bw : M.MemberSubset B w := fun b bb => sub b (plate.1 b bb)
  have lowD : Issue30SmallRelation Z w d :=
    ⟨fd.1.1,fun _ _ e => ⟨sub _ (fd.input_mem_of_pairMember e),fd.output_mem_of_pairMember e⟩⟩
  have lowT : Issue30SmallRelation Z w T :=
    ⟨plate.2.1,fun i l e => ⟨bw _ (plate.2.2.1 i l e).1,bw _ (plate.2.2.1 i l e).2⟩⟩
  obtain ⟨_,_,_,_,_,_,ff,df,small⟩ := plate
  have family : Issue30SmallFamily Z w B D := by
    refine ⟨ff,df,?_⟩
    intro i y iy
    have fy := small i y iy
    exact ⟨bw _ ((df _).mpr ⟨y,iy⟩),fy.1.1,fun _ _ e =>
      ⟨sub _ (fy.input_mem_of_pairMember e),fy.output_mem_of_pairMember e⟩⟩
  refine ⟨v.map (j a),v.map (j p),v.mem.mpr ((issue30_elem_mem el a S).mp as'),?_,?_⟩
  · rw [issue30_common_relation Z ZV ZN u v el hw same lowD,
      issue30_common_subset Z ZV ZN u v el hw same bw,
      issue30_common_relation Z ZV ZN u v el hw same lowT,
      issue30_common_family Z ZV ZN u v el hw same family]
    exact issue30_pack_image v (issue30_elem_pack Z ZV el old)
  · intro i α ia
    obtain ⟨l,β,lb,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 u.map u.inj u.full ia
    have bx := issue30_support_letter tr (sx a as') old lb
    have lw := sub _ ((typed a as' m mw d p B T D old (issue30_width_pull Z ZN u width)).2.2.1 l
      |>.mpr ⟨β,lb⟩)
    refine ⟨v.map (j β),v.mem.mpr ((issue30_elem_mem el β X).mp bx),
      represented β bx (ord l β lb),?_⟩
    rw [same l lw]
    exact (image_entry_iff_l v.map v.inj v.full (KP.exists_pair (ZF.modelsKP ZV)) ZN.1
      _ _ _).mp ((issue30_elem_entry Z ZV el l β p).mp lb)

#print axioms issue30_support_exists
#print axioms issue30_lift_of_elementary
end UltimateL.Intro.WeakCollapse
