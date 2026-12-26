import ColumnMathiasCCC
import ColumnActualCheck
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate NiceCond / niceCond_m (P L tau c a) in M :=
  ⟪a ∈ P ∧ a ≠ P ∧ mem_force_sat_l(P,L,P,a,c,tau)⟫
set_predicate NiceRow / niceRow_m (w P L b tau n D) in M using Z.1,J :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(D,w) ∧
    ∃ c,check_sat_l(b,n,c) ∧ (∀ q ∈ D,NiceCond(P,L,tau,c,q)) ∧
    ∀ p ∈ P,(∃ a,NiceCond(P,L,tau,c,a) ∧ cmp_sat_l(P,L,P,p,a)) →
      ∃ q ∈ D,cmp_sat_l(P,L,P,p,q)⟫
set_predicate NiceHit / niceHit_m (P L tau c D u) in M :=
  ⟪(∃ q ∈ D,below_sat_l(P,L,P,u,q)) ∨
    ∀ a ∈ P,NiceCond(P,L,tau,c,a) → ¬ cmp_sat_l(P,L,P,u,a)⟫

theorem nice_table_exists (AC : M.Models ZFC) {w P L b tau : M.Domain}
    (O : Cond_order_d M P L P) (hb : M.mem b P)
    (hc : Ccc_d M (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) w P L P)
    (hw : M.IsOmega w) (hHC : ∀ p,M.mem p P → HCActual (M:=M) w p) :
    ∃ F D,M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) F w D ∧
      HCActual (M:=M) w F ∧
      ∀ n r,Rd_entry_d n r F → NiceRow (ZFC.models_zf_l AC) w P L b tau n r := by
  let Z := ZFC.models_zf_l AC
  let K := ZF.modelsKP Z
  let J := kp_pair_l K
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z P
  let φ : BinarySchema 6 := ⟨closedₛ niceRow_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 6 := (((((⟨fun _=>w,fun _=>w⟩ : Env M 1).push P).push L).push b).push tau).push w
  have sat n r : φ.denote ρ n r ↔ NiceRow Z w P L b tau n r := by
    exact niceRow_sat_l Z ((ρ.push n).push r) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest
  obtain ⟨F,ff,fr⟩ := ZFC.uniformize_formula_l J AC φ ρ (X:=w) (Y:=D) (by
    intro n _
    obtain ⟨c,cs,_,_⟩ := zf_check_l M Z hb n
    obtainₛ A,ar := ⟪a ∈ P | NiceCond(P,L,tau,c,a)⟫
    obtain ⟨r,rA,rc,rp⟩ := ccc_predense_l O AC hc (fun q qr=>⟨((ar q).mp qr).1,fun eq=>((ar q).mp qr).2.2.1 (eq ▸ fun _=>Iff.rfl)⟩)
    have rP : M.MemberSubset r P := fun q qr=>((ar q).mp (rA q qr)).1
    refine ⟨r,(pow r).mpr rP,(sat n r).mpr ⟨rc,c,cs,fun q qr=>((ar q).mp (rA q qr)).2,?_⟩⟩
    intro p pp ⟨a,ac,pa⟩
    exact rp p pp ⟨a,(ar a).mpr ⟨ac.1,ac⟩,pa⟩)
  have spec n r (nr : Rd_entry_d n r F) := (sat n r).mp (fr n r nr)
  refine ⟨F,D,ff,hc_actual_function AC hw (ZF.exists_inclusionInjection Z J (fun _ h=>h))
    ff (fun n nw=>hc_nat AC hw nw) (fun n r nr=>?_ ),spec⟩
  obtain ⟨ct,c,cs,sub,_⟩ := spec n r nr
  exact hc_countable_set AC hw ct (fun q qr=>hHC q (sub q qr).1)

include Z in
theorem nice_row_generic {P L b tau w n D : M.Domain}
    {G : M.Domain → Prop} (O : Cond_order_d M P L P)
    (gen : Generic_d M P L P G)
    (row : NiceRow Z w P L b tau n D) :
    ∃ c,Check_d M b n c ∧
      ((∃ p,G p ∧ Mem_force_d M P L P p c tau) ↔ ∃ q,M.mem q D ∧ G q) := by
  obtain ⟨ct,c,cs,sub,pred⟩ := row
  refine ⟨c,cs,⟨?_,fun ⟨q,qd,qg⟩=>⟨q,qg,(sub q qd).2.2⟩⟩⟩
  rintro ⟨p,pg,pf⟩
  obtainₛ E,er := ⟪u ∈ P | NiceHit(P,L,tau,c,D,u)⟫
  obtain ⟨r,rg,re⟩ := gen.meets p pg E (fun u hu=>by
    by_cases hit : ∃ a,NiceCond P L tau c a ∧ Cmp_d M P L P u a
    · obtain ⟨q,qd,v,vu,vq⟩ := pred u hu.1 hit
      exact ⟨v,vu,(er v).mpr ⟨vu.1,.inl ⟨q,qd,vu.1,vu.2.1,vq⟩⟩⟩
    · exact ⟨u,below_refl_l O hu.1 hu.2.1,(er u).mpr ⟨hu.1,.inr (fun a ap ac ua=>hit ⟨a,ac,ua⟩)⟩⟩)
  rcases ((er r).mp re).2 with ⟨q,qd,rq⟩|no
  · exact ⟨q,qd,gen.upward r q rg (sub q qd).1 rq.2.2⟩
  · obtain ⟨v,vg,vr,vp⟩ := gen.directed r p rg pg
    exact (no p (gen.proper p pg).1 ⟨(gen.proper p pg).1,(fun eq=>(gen.proper p pg).2 (Z.1.eq_of_same_members p P eq)),pf⟩
      ⟨v,⟨(gen.proper v vg).1,(gen.proper v vg).2,vr⟩,vp⟩).elim

#print axioms nice_table_exists
#print axioms nice_row_generic
end UltimateL.RouteCol
