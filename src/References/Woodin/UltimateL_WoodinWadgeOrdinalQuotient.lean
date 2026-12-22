import UltimateL_WoodinWadgeAD
import YesMetaZFC.SetTheory.Ord.OrderType

/-! Quotient the native strict Wadge comparison by equality of its
predecessor sets. Semilinearity and ordinary reduction composition
suffice for the quotient order. The only well-foundedness needed to
take its internal ordinal type is the internal Martin–Monk minimum
statement for actual nonempty families of sets of reals. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing Reduction
universe u
variable {D : Structure.{u}} (Z : D.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def InternalWadgeMinimal (w R P : D.Domain) : Prop :=
  ∀ S, D.MemberSubset S P → (∃ A, D.mem A S) →
    ∃ A, D.mem A S ∧ ∀ B, D.mem B S → ¬ WadgeStrict w R B A

section Compare
variable {w R : D.Domain} (real : Baire_d I w R) (semi : UnaryWadgeSemilinearity w R)

include real in
private theorem strict_wadge_trans {A B C : D.Domain}
    (ab : WadgeStrict w R A B) (bc : WadgeStrict w R B C) : WadgeStrict w R A C :=
  ⟨reduces_trans Z real ab.1 bc.1,fun ca => ab.2 (reduces_trans Z real bc.1 ca)⟩

omit Z in
private theorem dual_reduction {A B A' B' : D.Domain}
    (ca : Cm_d R A A') (cb : Cm_d R B B') (ab : WadgeRed w R A B) : WadgeRed w R A' B' := by
  obtain ⟨f,map,law⟩ := ab
  exact ⟨f,map,fun x hx y hy xy =>
    ((ca x).trans (and_iff_right hx)).trans ((not_congr (law x hx y hy xy)).trans
      ((cb y).trans (and_iff_right hy)).symm)⟩

include real semi in
private theorem strict_right_dual {X Y Y' : D.Domain} (xR : D.MemberSubset X R)
    (yR : D.MemberSubset Y R) (cy : Cm_d R Y Y') (lt : WadgeStrict w R X Y) :
    WadgeStrict w R X Y' := by
  have y'R : D.MemberSubset Y' R := fun z hz => ((cy z).mp hz).1
  refine ⟨(semi Y' X Y y'R xR (cm_symm_l yR cy)).resolve_right lt.2,?_⟩
  intro h
  have back := dual_reduction (cm_symm_l yR cy) cy (reduces_trans Z real h lt.1)
  exact lt.2 (reduces_trans Z real back h)

include real semi in
private theorem compare_wadge_predecessors {X Y : D.Domain}
    (xR : D.MemberSubset X R) (yR : D.MemberSubset Y R) :
    WadgeStrict w R X Y ∨ WadgeStrict w R Y X ∨ ∀ A, D.MemberSubset A R →
      (WadgeStrict w R A X ↔ WadgeStrict w R A Y) := by
  have equiv {U V : D.Domain} (uv : WadgeRed w R U V) (vu : WadgeRed w R V U)
      (A : D.Domain) : WadgeStrict w R A U ↔ WadgeStrict w R A V := by
    exact ⟨fun a => ⟨reduces_trans Z real a.1 uv,fun vA => a.2 (reduces_trans Z real uv vA)⟩,
      fun a => ⟨reduces_trans Z real a.1 vu,fun uA => a.2 (reduces_trans Z real vu uA)⟩⟩
  by_cases xy : WadgeRed w R X Y
  · by_cases yx : WadgeRed w R Y X
    · exact .inr (.inr (fun a _ => equiv xy yx a))
    · exact .inl ⟨xy,yx⟩
  · by_cases yx : WadgeRed w R Y X
    · exact .inr (.inl ⟨yx,xy⟩)
    · obtain ⟨X',cx⟩ := cm_exists_l K R X
      obtain ⟨Y',cy⟩ := cm_exists_l K R Y
      have hx : WadgeRed w R X' Y := (semi X Y X' xR yR cx).resolve_left yx
      have hy : WadgeRed w R Y X' := dual_reduction (cm_symm_l yR cy) cx
        ((semi Y X Y' yR xR cy).resolve_left xy)
      have x'R : D.MemberSubset X' R := fun z hz => ((cx z).mp hz).1
      exact .inr (.inr (fun a aR => (show WadgeStrict w R a X ↔ WadgeStrict w R a X' from
        ⟨strict_right_dual Z real semi aR xR cx,strict_right_dual Z real semi aR x'R (cm_symm_l xR cx)⟩).trans
        (equiv hx hy a)))
end Compare

set_predicate WadgePredecessors / wadgePredecessors_m (w R P X C) in D using Z.1 :=
  ⟪∀ A, A ∈ C ↔ A ∈ P ∧ WadgeStrict(w,R,A,X)⟫

/-- The internal quotient is a well-order as soon as every actual
nonempty family has a strict-minimal element. No representatives of
all equivalence classes are chosen. -/
theorem ranked_wadge_of_internal_minima {w R P : D.Domain}
    (real : Baire_d I w R) (semi : UnaryWadgeSemilinearity w R)
    (power : D.IsPowerSetOf P R) (minimal : InternalWadgeMinimal w R P) :
    ∃ α f, RankedWadge w R P α f := by
  let hZF := Z
  obtain ⟨V,pow⟩ := ZF.exists_powerSet Z P
  obtainₛ F,fn,read := ⟪X ∈ P ↦ C ∈ V | C ∈ V ∧ WadgePredecessors(w,R,P,X,C)⟫ using I
  case total =>
    intro X _
    obtainₛ C,law := ⟪A ∈ P | WadgeStrict(w,R,A,X)⟫
    exact ⟨C,(pow C).mpr (fun A ha => ((law A).mp ha).1),law⟩
  case unique =>
    rintro X _ C E ⟨_,c⟩ ⟨_,e⟩
    exact Z.1.eq_of_same_members C E (fun A => (c A).trans (e A).symm)
  obtain ⟨Q,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have reps (x : D.Domain) (hx : D.mem x Q) : ∃ X, D.mem X P ∧ Rd_entry_d (M:=D) X x F := by
    obtain ⟨X,edge⟩ := (ran x).mp hx
    exact ⟨X,fn.input_mem_of_pairMember edge,edge⟩
  have preds {X x : D.Domain} (edge : Rd_entry_d (M:=D) X x F) :
      WadgePredecessors w R P X x := ((read _ _).mp edge).2.2
  obtainₛ L,rel,edge := ⟪x, y ∈ Q | x ⊆ y ∧ ¬ y ⊆ x⟫ using I
  have forward {X Y x y : D.Domain} (fx : Rd_entry_d (M:=D) X x F)
      (fy : Rd_entry_d (M:=D) Y y F) (lt : WadgeStrict w R X Y) : Rd_entry_d (M:=D) x y L := by
    refine (edge x y).mpr ⟨(ran x).mpr ⟨X,fx⟩,(ran y).mpr ⟨Y,fy⟩,?_,?_⟩
    · intro A hx
      obtain ⟨aP,lt₀⟩ := (preds fx A).mp hx
      exact (preds fy A).mpr ⟨aP,strict_wadge_trans Z real lt₀ lt⟩
    · intro no
      have inside := (preds fy X).mpr ⟨fn.input_mem_of_pairMember fx,lt⟩
      obtain ⟨_,h,n⟩ := (preds fx X).mp (no X inside)
      exact n h
  have compare {X Y x y : D.Domain} (fx : Rd_entry_d (M:=D) X x F)
      (fy : Rd_entry_d (M:=D) Y y F) :
      WadgeStrict w R X Y ∨ WadgeStrict w R Y X ∨ D.SameMembers x y := by
    rcases compare_wadge_predecessors Z real semi ((power X).mp (fn.input_mem_of_pairMember fx))
      ((power Y).mp (fn.input_mem_of_pairMember fy)) with l|l|same
    · exact .inl l
    · exact .inr (.inl l)
    · exact .inr (.inr (fun A => (preds fx A).trans ((and_congr_right fun aP =>
        same A ((power A).mp aP)).trans (preds fy A).symm)))
  have backward {X Y x y : D.Domain} (fx : Rd_entry_d (M:=D) X x F)
      (fy : Rd_entry_d (M:=D) Y y F) (xy : Rd_entry_d (M:=D) x y L) : WadgeStrict w R X Y := by
    rcases compare fx fy with l|l|same
    · exact l
    · exact (((edge y x).mp (forward fy fx l)).2.2.2 ((edge x y).mp xy).2.2.1).elim
    · exact (((edge x y).mp xy).2.2.2 (fun a h => (same a).mpr h)).elim
  have order : D.IsSetCodedWellOrder I L Q := by
    refine ⟨⟨rel.1,⟨?_,?_⟩,?_⟩,?_⟩
    · intro x _ xx
      exact ((edge x x).mp xx).2.2.2 (fun _ h => h)
    · intro x hx y hy z hz xy yz
      obtain ⟨X,_,fx⟩ := reps x hx
      obtain ⟨Y,_,fy⟩ := reps y hy
      obtain ⟨B,_,fz⟩ := reps z hz
      exact forward fx fz (strict_wadge_trans Z real (backward fx fy xy) (backward fy fz yz))
    · intro x hx y hy
      obtain ⟨X,_,fx⟩ := reps x hx
      obtain ⟨Y,_,fy⟩ := reps y hy
      rcases compare fx fy with l|l|same
      · exact .inr (.inl (forward fx fy l))
      · exact .inr (.inr (forward fy fx l))
      · exact .inl same
    · rintro S sub ⟨x,hx⟩
      obtainₛ Pull,hit := ⟪A ∈ P | ∃ c ∈ S, rd_entry0_sat_l(A,c,F)⟫
      obtain ⟨X,xP,fx⟩ := reps x (sub x hx)
      obtain ⟨A,aPull,min⟩ := minimal Pull (fun A h => ((hit A).mp h).1)
        ⟨X,(hit X).mpr ⟨xP,x,hx,fx⟩⟩
      obtain ⟨_,a,as,fa⟩ := (hit A).mp aPull
      refine ⟨a,as,?_⟩
      intro y hy
      obtain ⟨Y,yP,fy⟩ := reps y (sub y hy)
      rcases compare fa fy with l|l|same
      · exact .inr (forward fa fy l)
      · exact (min Y ((hit Y).mpr ⟨yP,y,hy,fy⟩) l).elim
      · exact .inl same
  obtain ⟨α,typ,_⟩ := ZF.wellOrderType_existsUnique Z I order
  have oα := typ.isOrdinal Z I order
  obtain ⟨j,jc,jr⟩ := typ
  have jf : D.IsSetFunctionFromTo I j Q α := by
    refine ⟨jc.1,jc.2.1,?_⟩
    intro x hx
    obtain ⟨y,xy⟩ := (jc.2.1 x).mp hx
    exact ⟨y,(jr y).mpr ⟨x,xy⟩,xy⟩
  have fnQ : D.IsSetFunctionFromTo I F P Q := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro X hX
    obtain ⟨q,_,xq⟩ := fn.2.2 X hX
    exact ⟨q,(ran q).mpr ⟨X,xq⟩,xq⟩
  obtainₛ f,ff,values := ⟪j ∘ F⟫ via fnQ,jf
  refine ⟨α,f,power,oα,fn0_of_function_l K ff,?_,?_⟩
  · intro k ka
    obtain ⟨x,xk⟩ := (jr k).mp ka
    obtain ⟨X,xP,fx⟩ := reps x (jf.input_mem_of_pairMember xk)
    exact ⟨X,xP,(values X k).mpr ⟨xP,x,fx,xk⟩⟩
  · intro X _ Y _ a _ b _ xa yb
    obtain ⟨_,x,fx,xj⟩ := (values X a).mp xa
    obtain ⟨_,y,fy,yj⟩ := (values Y b).mp yb
    exact (Iff.intro (forward fx fy) (backward fx fy)).trans (jc.relation_iff_mem Z I order xj yj)

include Z in
/-- Conversely, an actual ordinal rank map gives an internal strict
minimum in each nonempty family, by minimizing its ordinal image. -/
theorem internal_minima_of_ranked_wadge {w R P α f : D.Domain}
    (rank : RankedWadge w R P α f) : InternalWadgeMinimal w R P := by
  let hZF := Z
  intro S sub ne
  obtain ⟨_,ord,ff,_,cmp⟩ := rank
  obtainₛ V,read := ⟪i ∈ α | ∃ X ∈ S, rd_entry0_sat_l(X,i,f)⟫
  obtain ⟨X,hX⟩ := ne
  obtain ⟨i,hi,xi⟩ := ff.2.1 X (sub X hX)
  obtain ⟨j,jV,least⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨hi,X,hX,xi⟩⟩
  obtain ⟨ja,A,aS,aj⟩ := (read j).mp jV
  refine ⟨A,aS,?_⟩
  intro B bS ba
  obtain ⟨k,ka,bk⟩ := ff.2.1 B (sub B bS)
  exact least k ((read k).mpr ⟨ka,B,bS,bk⟩)
    ((cmp B (sub B bS) A (sub A aS) k ka j ja bk aj).mp ba)

/-- Under the actual AD sentence, the exact missing input for the
internal ordinal rank is the Martin–Monk minimum statement. It ranges
only over sets and functions of the object model. -/
theorem ranked_wadge_iff_internal_minima_of_ad {w R P : D.Domain}
    (real : Baire_d I w R) (ad : D.SatisfiesSentence Axioms.ad_axiom)
    (power : D.IsPowerSetOf P R) :
    (∃ α f, RankedWadge w R P α f) ↔ InternalWadgeMinimal w R P :=
  ⟨fun ⟨_,_,r⟩ => internal_minima_of_ranked_wadge Z r,
    ranked_wadge_of_internal_minima Z real (unary_wadge_semilinearity_of_ad_sentence Z real ad) power⟩

#print axioms ranked_wadge_of_internal_minima
#print axioms internal_minima_of_ranked_wadge
#print axioms ranked_wadge_iff_internal_minima_of_ad
end UltimateL.Intro.WeakCollapse

