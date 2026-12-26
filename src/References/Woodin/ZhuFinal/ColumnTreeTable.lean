import ColumnHCCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {Q M : Structure.{0}} (V : Q.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP V)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate TreeTableRead / treeTableRead_m (F B h n) in M :=
  ⟪∃ r q,rd_entry0_sat_l(n,r,B) ∧ q ∈ r ∧ ∃ t C,kpair0_sat_l(q,t,C) ∧ TreeFits(F,h,t,C)⟫

include V Z in
theorem tree_table_read_image (e : FullMap Q M) {F B h n : Q.Domain} :
    TreeTableRead (M:=Q) F B h n ↔ TreeTableRead (M:=M) (e.map F) (e.map B) (e.map h) (e.map n) := by
  have tree {t C : Q.Domain} :
      TreeFits (M:=Q) F h t C ↔ TreeFits (M:=M) (e.map F) (e.map h) (e.map t) (e.map C) := by
    have sub {a b : Q.Domain} : M.MemberSubset (e.map a) (e.map b) ↔ Q.MemberSubset a b := image_subset_iff_l e.map e.inj e.full
    refine ⟨fun ⟨th,all⟩=>⟨sub.mpr th,?_⟩,fun ⟨th,all⟩=>⟨sub.mp th,?_⟩⟩
    · intro s sf sh
      obtain ⟨a,af,rfl⟩ := (e.full F s).mp sf
      exact e.mem.mpr (all a af (sub.mp sh))
    · exact fun a af ah=>e.mem.mp (all (e.map a) (e.mem.mpr af) (sub.mpr ah))
  constructor
  · rintro ⟨r,q,nr,qr,t,C,pair,fit⟩
    exact ⟨e.map r,e.map q,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1 ..).mp nr,
      e.mem.mpr qr,e.map t,e.map C,image_kpair_l e.map e.full pair,tree.mp fit⟩
  · rintro ⟨r,q,nr,qr,t,C,pair,fit⟩
    obtain ⟨n',r',nr',nn,rfl⟩ := image_entry_pull_l (ZF.modelsKP V) Z.1 e.map e.inj e.full nr
    have ne := e.inj nn
    subst n'
    obtain ⟨q',qr',rfl⟩ := (e.full r' q).mp qr
    obtain ⟨t',C',pair',rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP V) Z.1 e.map e.inj e.full pair
    exact ⟨r',q',nr',qr',t',C',pair',tree.mpr fit⟩

include V Z in
theorem tree_table_subset_capture (e : FullMap Q M) {F B h w : Q.Domain} {u : M.Domain}
    (sub : M.MemberSubset u (e.map w))
    (read : ∀ n,M.mem n (e.map w) →
      (M.mem n u ↔ TreeTableRead (M:=M) (e.map F) (e.map B) (e.map h) n)) :
    ∃ a,e.map a=u := by
  obtainₛ A,ar := ⟪n ∈ w | TreeTableRead(F,B,h,n)⟫
  refine ⟨A,Z.1.eq_of_same_members _ _ (fun n=>⟨?_,?_⟩)⟩
  · intro nA
    obtain ⟨i,iA,rfl⟩ := (e.full A n).mp nA
    obtain ⟨iw,ir⟩ := (ar i).mp iA
    exact (read (e.map i) (e.mem.mpr iw)).mpr ((tree_table_read_image V Z e).mp ir)
  · intro nu
    obtain ⟨i,iw,rfl⟩ := (e.full w n).mp (sub n nu)
    exact e.mem.mpr ((ar i).mpr ⟨iw,(tree_table_read_image V Z e).mpr ((read (e.map i) (e.mem.mpr iw)).mp nu)⟩)
#print axioms tree_table_subset_capture
end UltimateL.RouteCol
