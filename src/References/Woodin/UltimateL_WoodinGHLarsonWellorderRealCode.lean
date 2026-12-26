import UltimateL_WoodinGHLarsonWellorderDecode

/-! An ordinal almost-disjoint code for a relation, and its actual
readout inside a full submodel containing the old chart, the old
almost-disjoint columns and the new real. Only the real code is
new; the old enumeration is recovered by the internal order collapse. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- This is the bounded cofinal-intersection test of Co_code_real_d. -/
set_predicate GhLarsonADCodeCofinal / ghLarsonADCodeCofinal_m (w y z) in M :=
  ⟪∀ n ∈ w, ∃ m ∈ y, n ∈ m ∧ m ∈ z⟫

set_predicate GhLarsonReadCodedOrder / ghLarsonReadCodedOrder_m (w κ P C Y T y a b) in M :=
  ⟪∃ i ∈ κ, ∃ p ∈ P, rd_entry0_sat_l(i,p,C) ∧ kpair0_sat_l(p,a,b) ∧
    ∃ z ∈ Y, rd_entry0_sat_l(i,z,T) ∧ GhLarsonADCodeCofinal(w,y,z)⟫

include Z in
/-- Collect the literal ordinal addresses of the stored old relation.
The chart is fixed before the relation is coded. -/
theorem gh_larson_order_ordinal_code {κ P A C W : M.Domain}
    (cart : M.IsCartesianProduct J P A A) (chart : M.IsSetBijectionFromTo J C κ P) :
    ∃ B, M.MemberSubset B κ ∧ ∀ a b, M.mem a A → M.mem b A →
      (Rd_entry_d a b W ↔ ∃ i, M.mem i B ∧ ∃ p, M.mem p P ∧ Rd_entry_d i p C ∧ KPair_d M p a b) := by
  obtainₛ B,read := ⟪i ∈ κ | ∃ p ∈ P, ∃ a ∈ A, ∃ b ∈ A,
    rd_entry0_sat_l(i,p,C) ∧ kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(a,b,W)⟫
  refine ⟨B,fun i ib => ((read i).mp ib).1,fun a b aa ba => ⟨?_,?_⟩⟩
  · intro ab
    obtain ⟨p,pt⟩ := J.total a b
    have pp := (cart p).mpr ⟨a,aa,b,ba,pt⟩
    obtain ⟨i,iκ,ip⟩ := chart.2 p pp
    exact ⟨i,(read i).mpr ⟨iκ,p,pp,a,aa,b,ba,ip,pt,ab⟩,p,pp,ip,pt⟩
  · rintro ⟨i,ib,p,_,ip,pt⟩
    obtain ⟨_,q,_,c,_,d,_,iq,qt,cd⟩ := (read i).mp ib
    have eq := chart.1.1.1.2 i q p iq ip
    obtain ⟨ca,db⟩ := J.injective (eq ▸ qt) pt
    exact db ▸ ca ▸ cd

include Z in
private theorem larson_read_coded_order_image {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {w κ P C Y T y a b : M.Domain} :
    GhLarsonReadCodedOrder w κ P C Y T y a b ↔
      GhLarsonReadCodedOrder (e.map w) (e.map κ) (e.map P) (e.map C)
        (e.map Y) (e.map T) (e.map y) (e.map a) (e.map b) := by
  let L := kp_pair_l (ZF.modelsKP V)
  have entry i z R := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 i z R
  have cf z : GhLarsonADCodeCofinal w y z ↔ GhLarsonADCodeCofinal (e.map w) (e.map y) (e.map z) := by
    constructor
    · intro h n nw
      obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
      obtain ⟨j,jy,ij,jz⟩ := h i iw
      exact ⟨e.map j,e.mem.mpr jy,e.mem.mpr ij,e.mem.mpr jz⟩
    · intro h i iw
      obtain ⟨j,jy,ij,jz⟩ := h (e.map i) (e.mem.mpr iw)
      obtain ⟨k,ky,rfl⟩ := (e.full y j).mp jy
      exact ⟨k,ky,e.mem.mp ij,e.mem.mp jz⟩
  constructor
  · rintro ⟨i,ik,p,pp,ip,pab,z,zy,iz,hit⟩
    exact ⟨e.map i,e.mem.mpr ik,e.map p,e.mem.mpr pp,(entry i p C).mp ip,
      image_kpair_l e.map e.full pab,e.map z,e.mem.mpr zy,(entry i z T).mp iz,(cf z).mp hit⟩
  · rintro ⟨i,ik,p,pp,ip,pab,z,zy,iz,hit⟩
    obtain ⟨i',iκ,rfl⟩ := (e.full κ i).mp ik
    obtain ⟨p',pP,rfl⟩ := (e.full P p).mp pp
    obtain ⟨z',zY,rfl⟩ := (e.full Y z).mp zy
    obtain ⟨q,qab⟩ := J.total a b
    have eq := e.inj (L.unique (image_kpair_l e.map e.full qab) pab)
    exact ⟨i',iκ,p',pP,(entry i' p' C).mpr ip,eq ▸ qab,z',zY,(entry i' z' T).mpr iz,(cf z').mpr hit⟩

include Z in
private theorem larson_wellorder_reflect_full {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {A W : M.Domain} (rel : M.IsSetRelation J W)
    (well : N.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP V)) (e.map W) (e.map A)) :
    M.IsSetCodedWellOrder J W A := by
  have en a b := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 a b W
  refine ⟨⟨rel,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro a aa az
    exact well.irrefl (e.mem.mpr aa) ((en a a).mp az)
  · intro a aa b ba c ca ab bc
    exact (en a c).mpr (well.trans (e.mem.mpr aa) (e.mem.mpr ba) (e.mem.mpr ca)
      ((en a b).mp ab) ((en b c).mp bc))
  · intro a aa b ba
    rcases well.compare (e.mem.mpr aa) (e.mem.mpr ba) with eq|lt|gt
    · have same := e.inj (V.1.eq_of_same_members _ _ eq)
      exact .inl (same ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((en a b).mpr lt))
    · exact .inr (.inr ((en b a).mpr gt))
  · intro S asub ⟨a,aa⟩
    obtain ⟨c,cs,min⟩ := well.least (e.map S) ((image_subset_iff_l e.map e.inj e.full).mpr asub)
      ⟨e.map a,e.mem.mpr aa⟩
    obtain ⟨b,bs,rfl⟩ := (e.full S c).mp cs
    refine ⟨b,bs,fun a aa => ?_⟩
    rcases min (e.map a) (e.mem.mpr aa) with eq|lt
    · have same := e.inj (V.1.eq_of_same_members _ _ eq)
      exact .inl (same ▸ fun _ => Iff.rfl)
    · exact .inr ((en b a).mpr lt)

include Z in
/-- Recover an arbitrary coded binary relation on the same old carrier.
This does not require that the relation be an order. -/
theorem gh_larson_decode_old_relation_from_ad_real
    {N : Structure.{v}} (V : N.Models ZF) (e : FullMap M N)
    {w κ A P C Y T y : M.Domain} {B W : N.Domain}
    (typed : N.IsSetRelationOn (kp_pair_l (ZF.modelsKP V)) W (e.map A))
    (oldcode : ∀ a b, N.mem a (e.map A) → N.mem b (e.map A) →
      (Rd_entry_d a b W ↔ ∃ i, N.mem i (e.map κ) ∧ ∃ p, N.mem p (e.map P) ∧
        Rd_entry_d i p (e.map C) ∧ KPair_d N p a b ∧ N.mem i B))
    (columns : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) (e.map T) (e.map κ) (e.map Y))
    (code : ∀ i z, Rd_entry_d i z (e.map T) →
      (N.mem i B ↔ GhLarsonADCodeCofinal (e.map w) (e.map y) z)) :
    ∃ W₀, e.map W₀ = W ∧ M.IsSetRelationOn J W₀ A := by
  let L := kp_pair_l (ZF.modelsKP V)
  obtainₛ W₀,rel,read := ⟪a,b ∈ A | GhLarsonReadCodedOrder(w,κ,P,C,Y,T,y,a,b)⟫ using J
  have eqn a b (aa : N.mem a (e.map A)) (ba : N.mem b (e.map A)) :
      Rd_entry_d a b W ↔ GhLarsonReadCodedOrder (e.map w) (e.map κ) (e.map P)
        (e.map C) (e.map Y) (e.map T) (e.map y) a b := by
    refine (oldcode a b aa ba).trans ⟨?_,?_⟩
    · rintro ⟨i,ik,p,pp,ip,pab,ib⟩
      obtain ⟨z,zy,iz⟩ := columns.2.2 i ik
      exact ⟨i,ik,p,pp,ip,pab,z,zy,iz,(code i z iz).mp ib⟩
    · rintro ⟨i,ik,p,pp,ip,pab,z,_,iz,hit⟩
      exact ⟨i,ik,p,pp,ip,pab,(code i z iz).mpr hit⟩
  have relQ : N.IsSetRelation L (e.map W₀) := fun p hp => by
    obtain ⟨q,hq,rfl⟩ := (e.full W₀ p).mp hp
    obtain ⟨a,b,ab⟩ := rel.1 q hq
    exact ⟨e.map a,e.map b,image_kpair_l e.map e.full ab⟩
  have eqW : e.map W₀ = W := by
    apply relQ.eq_of_pairMember_iff V.1 typed.1
    intro a b
    constructor
    · intro ab
      obtain ⟨x,y,xy,rfl,rfl⟩ := (image_entries_l e.map e.full rel.1 a b).mp ab
      obtain ⟨xA,yA,hit⟩ := (read x y).mp xy
      exact (eqn (e.map x) (e.map y) (e.mem.mpr xA) (e.mem.mpr yA)).mpr
        ((larson_read_coded_order_image Z V e).mp hit)
    · intro ab
      obtain ⟨aA,bA⟩ := typed.2 a b ab
      obtain ⟨x,xA,rfl⟩ := (e.full A a).mp aA
      obtain ⟨y',yA,rfl⟩ := (e.full A b).mp bA
      have hit := (larson_read_coded_order_image Z V e).mpr ((eqn (e.map x) (e.map y')
        (e.mem.mpr xA) (e.mem.mpr yA)).mp ab)
      exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 x y' W₀).mp
        ((read x y').mpr ⟨xA,yA,hit⟩)
  exact ⟨W₀,eqW,rel⟩

include Z in
/-- In the submodel containing the new real and the old tables,
construct the wellorder and decode the *same* old enumeration.
The outer model may contain many additional reals and subsets. -/
theorem gh_larson_decode_old_enumeration_from_ad_real
    {N : Structure.{v}} (V : N.Models ZF) (e : FullMap M N)
    {w κ A P C Y T y : M.Domain} {B W Ω f : N.Domain}
    (enum : GhLarsonOrderEnumeration V (e.map A) W Ω f)
    (typed : N.IsSetRelationOn (kp_pair_l (ZF.modelsKP V)) W (e.map A))
    (oldcode : ∀ a b, N.mem a (e.map A) → N.mem b (e.map A) →
      (Rd_entry_d a b W ↔ ∃ i, N.mem i (e.map κ) ∧ ∃ p, N.mem p (e.map P) ∧
        Rd_entry_d i p (e.map C) ∧ KPair_d N p a b ∧ N.mem i B))
    (columns : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) (e.map T) (e.map κ) (e.map Y))
    (code : ∀ i z, Rd_entry_d i z (e.map T) →
      (N.mem i B ↔ GhLarsonADCodeCofinal (e.map w) (e.map y) z)) :
    ∃ W₀ Ω₀ f₀ k₀, e.map W₀ = W ∧ e.map Ω₀ = Ω ∧ e.map f₀ = f ∧
      M.IsSetCodedWellOrder J W₀ A ∧ GhLarsonOrderEnumeration Z A W₀ Ω₀ f₀ ∧
      M.IsSetBijectionFromTo J k₀ A Ω₀ ∧
      ∀ a i, Rd_entry_d a i k₀ ↔ Rd_entry_d (e.map i) (e.map a) f := by
  obtain ⟨W₀,eqW,rel⟩ := gh_larson_decode_old_relation_from_ad_real Z V e
    typed oldcode columns code
  have well := gh_larson_order_enumeration_wellorder V typed.1 enum
  have inside := larson_wellorder_reflect_full Z V e rel.1 (eqW.symm ▸ well)
  obtain ⟨Ω₀,f₀,k₀,original,kb,reverse,_⟩ := gh_larson_decode_wellorder Z inside
  have moved := gh_larson_order_enumeration_image Z V e original
  obtain ⟨eo,ef⟩ := gh_larson_decode_order_enumeration_unique V well (eqW ▸ moved) enum
  refine ⟨W₀,Ω₀,f₀,k₀,eqW,eo,ef,inside,original,kb,fun a i => (reverse a i).trans ?_⟩
  exact ef ▸ image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 i a f₀

#print axioms gh_larson_order_ordinal_code
#print axioms gh_larson_decode_old_relation_from_ad_real
#print axioms gh_larson_decode_old_enumeration_from_ad_real
end UltimateL.Intro.RankMarker
