import UBOrdinalRecordDecode
import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate OrdinalTable / ordinalTable_m (H C) in M using I :=
  ⟪∀ c, c ∈ C ↔ ∃ i A a, rd_entry0_sat_l(i,A,H) ∧ a ∈ A ∧ oc_pair_sat_l(i,a,c)⟫
set_predicate OrdinalRow / ordinalRow_m (C i A bnd) in M using I :=
  ⟪∀ a, a ∈ A ↔ a ∈ bnd ∧ ∃ c ∈ C, oc_pair_sat_l(i,a,c)⟫

include Z in
theorem ordinal_table_exists {n bnd H : M.Domain} (on : M.IsOrdinal n) (obnd : M.IsOrdinal bnd)
    (fn : M.IsSetFunction I H) (dom : M.IsDomainOf I n H)
    (row : ∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd) :
    ∃ C, (∀ c, M.mem c C → M.IsOrdinal c) ∧ OrdinalTable Z H C := by
  -- Keep the existing public parameter for compatibility.
  have _ := fn
  obtainₛ P,prod := ⟪n × bnd⟫ using I
  obtainₛ T,cut := ⟪p ∈ P | ∃ i ∈ n, ∃ a ∈ bnd, kpair0_sat_l(p,i,a) ∧
    ∃ A, rd_entry0_sat_l(i,A,H) ∧ a ∈ A⟫
  have total p (pt : M.mem p T) : ∃ c, PairRecord Z p c := by
    obtain ⟨_,i,inn,a,abnd,ia,_⟩ := (cut p).mp pt
    obtain ⟨c,_,rec⟩ := pair_record_exists Z (on.mem inn) (obnd.mem abnd) ia
    exact ⟨c,rec⟩
  obtain ⟨C,ord,code⟩ := pair_rel_code_exists Z total
  refine ⟨C,ord,fun c=>(code c).trans ⟨?_,?_⟩⟩
  · rintro ⟨p,pt,i,a,pa,ia⟩
    obtain ⟨_,i',in',a',abnd,pa',A,iA,aA⟩ := (cut p).mp pt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    exact ⟨i,A,a,iA,aA,ia⟩
  · rintro ⟨i,A,a,iA,aA,ia⟩
    have inn := (dom i).mpr ⟨A,iA⟩
    have abnd := row i A iA a aA
    obtain ⟨p,pa⟩ := I.total i a
    exact ⟨p,(cut p).mpr ⟨(prod p).mpr ⟨i,inn,a,abnd,pa⟩,i,inn,a,abnd,pa,A,iA,aA⟩,i,a,pa,ia⟩

include Z in
theorem ordinal_table_unique {n H H' C : M.Domain} (on : M.IsOrdinal n)
    (hf : M.IsSetFunction I H) (hd : M.IsDomainOf I n H)
    (gf : M.IsSetFunction I H') (gd : M.IsDomainOf I n H')
    (ord : ∀ i A, Rd_entry_d i A H → ∀ a, M.mem a A → M.IsOrdinal a)
    (ord' : ∀ i A, Rd_entry_d i A H' → ∀ a, M.mem a A → M.IsOrdinal a)
    (p : OrdinalTable Z H C) (q : OrdinalTable Z H' C) : H=H' := by
  have rows i A B (iA : Rd_entry_d i A H) (iB : Rd_entry_d i B H') : A=B := by
    apply Z.1.eq_of_same_members
    intro a
    constructor
    · intro aa
      obtain ⟨c,code⟩ := oc_pair_exists_l I Z (on.mem ((hd i).mpr ⟨A,iA⟩)) (ord i A iA a aa)
      obtain ⟨j,B',b,jB,bb,bc⟩ := (q c).mp ((p c).mpr ⟨i,A,a,iA,aa,code⟩)
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z code bc
      exact (gf.2 i B' B jB iB) ▸ bb
    · intro ab
      obtain ⟨c,code⟩ := oc_pair_exists_l I Z (on.mem ((gd i).mpr ⟨B,iB⟩)) (ord' i B iB a ab)
      obtain ⟨j,A',b,jA,bb,bc⟩ := (p c).mp ((q c).mpr ⟨i,B,a,iB,ab,code⟩)
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z code bc
      exact (hf.2 i A' A jA iA) ▸ bb
  apply hf.1.eq_of_pairMember_iff Z.1 gf.1
  intro i A
  constructor
  · intro iA
    obtain ⟨B,iB⟩ := (gd i).mp ((hd i).mpr ⟨A,iA⟩)
    exact (rows i A B iA iB).symm ▸ iB
  · intro iA
    obtain ⟨B,iB⟩ := (hd i).mp ((gd i).mpr ⟨A,iA⟩)
    exact (rows i B A iB iA) ▸ iB

variable {N : Structure.{v}} (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem ordinal_table_decode (e : FullMap N M) {n bnd C : N.Domain} {H : M.Domain}
    (on : N.IsOrdinal n) (obnd : N.IsOrdinal bnd)
    (hf : M.IsSetFunction I H) (hd : M.IsDomainOf I (e.map n) H)
    (row : ∀ i A, Rd_entry_d i A H → M.MemberSubset A (e.map bnd))
    (code : OrdinalTable Z H (e.map C)) :
    ∃ H₀, e.map H₀=H ∧ N.IsSetFunction J H₀ ∧ N.IsDomainOf J n H₀ ∧
      (∀ i A, Rd_entry_d i A H₀ → N.MemberSubset A bnd) ∧ OrdinalTable W H₀ C := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W bnd
  obtainₛ (point) H₀,hf₀,hr₀ := ⟪i ∈ n ↦ A ∈ P | OrdinalRow(C,i,A,bnd)⟫ using J
  case value =>
    intro i inn
    obtainₛ A,cut := ⟪a ∈ bnd | ∃ c ∈ C, oc_pair_sat_l(i,a,c)⟫ using J
    exact ⟨A,(pow A).mpr (fun a aa=>((cut a).mp aa).1),cut,
      fun B rb=>W.1.eq_of_same_members _ _ fun a=>(cut a).trans (rb a).symm⟩
  have rows i A B (iA : Rd_entry_d i A H₀) (iB : Rd_entry_d (e.map i) B H) : e.map A=B := by
    have ra := ((hr₀ i A).mp iA).2
    have iN := hf₀.input_mem_of_pairMember iA
    refine Z.1.eq_of_same_members _ _ fun b=>⟨?_,?_⟩
    · intro ba
      obtain ⟨a,aa,rfl⟩ := (e.full A b).mp ba
      obtain ⟨abnd,c,cc,pair⟩ := (ra a).mp aa
      obtain ⟨j,B',b,jB,bb,qp⟩ := (code _).mp (e.mem.mpr cc)
      have up := oc_pair_image_l W Z e.map e.inj e.full pair
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z up qp
      exact (hf.2 (e.map i) B' B jB iB) ▸ bb
    · intro bb
      obtain ⟨b,bbnd,rfl⟩ := (e.full bnd b).mp (row _ B iB b bb)
      obtain ⟨c,cp⟩ := oc_pair_exists_l J W (on.mem iN) (obnd.mem bbnd)
      have cc := (code _).mpr ⟨e.map i,B,e.map b,iB,bb,oc_pair_image_l W Z e.map e.inj e.full cp⟩
      exact e.mem.mpr ((ra b).mpr ⟨bbnd,c,e.mem.mp cc,cp⟩)
  have im := KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full hf₀
  have eq : e.map H₀=H := by
    apply im.1.1.eq_of_pairMember_iff Z.1 hf.1
    intro i A
    constructor
    · intro iA
      obtain ⟨j,B,jB,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full iA
      obtain ⟨D,jD⟩ := (hd (e.map j)).mp (e.mem.mpr (hf₀.input_mem_of_pairMember jB))
      exact (rows j B D jB jD).symm ▸ jD
    · intro iA
      obtain ⟨j,jn,rfl⟩ := (e.full n i).mp ((hd i).mpr ⟨A,iA⟩)
      obtain ⟨B,_,jB⟩ := hf₀.2.2 j jn
      exact (rows j B A jB iA) ▸ ((bool_entry_image Z W e).mp jB)
  refine ⟨H₀,eq,hf₀.1,hf₀.2.1,fun i A iA a aa=>((((hr₀ i A).mp iA).2 a).mp aa).1,?_⟩
  intro c
  constructor
  · intro cc
    obtain ⟨i,A,a,iA,aA,cp⟩ := (code _).mp (e.mem.mpr cc)
    obtain ⟨i',A',iA',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (eq.symm ▸ iA)
    obtain ⟨a',a'A,rfl⟩ := (e.full A' a).mp aA
    have inn := hf₀.input_mem_of_pairMember iA'
    have abnd := (((hr₀ i' A').mp iA').2 a').mp a'A |>.1
    obtain ⟨c',cp'⟩ := oc_pair_exists_l J W (on.mem inn) (obnd.mem abnd)
    have eqc := e.inj (oc_pair_unique_l I Z (oc_pair_image_l W Z e.map e.inj e.full cp') cp)
    exact ⟨i',A',a',iA',a'A,eqc ▸ cp'⟩
  · rintro ⟨i,A,a,iA,aA,cp⟩
    exact e.mem.mp ((code _).mpr ⟨e.map i,e.map A,e.map a,eq ▸ (bool_entry_image Z W e).mp iA,e.mem.mpr aA,
      oc_pair_image_l W Z e.map e.inj e.full cp⟩)

#print axioms ordinal_table_exists
#print axioms ordinal_table_unique
#print axioms ordinal_table_decode
end UltimateL.HODSeat.UBScaleSource
