import ColumnHCActualCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {Q : Structure.{0}} (V : Q.Models ZF)
local_alias "K" => ZF.modelsKP V
local_alias "I" => kp_pair_l K

set_predicate TableFromCode / tableFromCode_m (w o f g B h u a) in Q :=
  ⟪(∃ b,HCDecoded(w,o,f,g,u,b) ∧ ∀ n,n ∈ a ↔ n ∈ w ∧ TreeTableRead(B,b,h,n)) ∨
    ((∀ b,¬ HCDecoded(w,o,f,g,u,b)) ∧ (∀ n ∈ a,⊥))⟫

include V in
theorem all_code_tables_countable {w R o f g B h enum : Q.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (fn : Q.IsSetFunctionFromTo I enum w R) :
    ∃ A, (∃ E,Q.IsSetFunctionFromTo I E w A ∧ Q.IsSetSurjectiveOnto I E w A) ∧
      ∀ i u b a,Rd_entry_d i u enum → HCDecoded (M:=Q) w o f g u b →
        (∀ n,Q.mem n a ↔ Q.mem n w ∧ TreeTableRead (M:=Q) B b h n) → Q.mem a A := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet V w
  obtainₛ (point) E,ef,er := ⟪i ∈ w ↦ a ∈ P | a ∈ P ∧ ∃ u,rd_entry0_sat_l(i,u,enum) ∧ TableFromCode(w,o,f,g,B,h,u,a)⟫ using I
  case total =>
    intro i iw
    obtain ⟨u,uR,iu⟩ := fn.2.2 i iw
    by_cases valid : ∃ b,HCDecoded (M:=Q) w o f g u b
    · obtain ⟨b,bd⟩ := valid
      obtainₛ a,ar := ⟪n ∈ w | TreeTableRead(B,b,h,n)⟫
      exact ⟨a,(pow a).mpr (fun n na=>((ar n).mp na).1),u,iu,.inl ⟨b,bd,ar⟩⟩
    · obtain ⟨e,ee⟩ := KP.exists_empty K
      exact ⟨e,(pow e).mpr (fun n ne=>(ee n ne).elim),u,iu,.inr ⟨fun b bd=>valid ⟨b,bd⟩,ee⟩⟩
  case unique =>
    intro i iw a b ⟨ap,u,iu,ua⟩ ⟨bp,v,iv,vb⟩
    have eq := fn.1.2 _ _ _ iu iv
    subst v
    rcases ua with ⟨x,ux,xr⟩|⟨no,ae⟩
    · rcases vb with ⟨y,uy,yr⟩|⟨no,be⟩
      · have eq := hc_decode_unique V real.1 idx (fn0_of_function_l K ((real.2 u).mp (fn.output_mem_of_pairMember iu))) ux uy
        subst y
        exact V.1.eq_of_same_members a b (fun n=>(xr n).trans (yr n).symm)
      · exact (no x ux).elim
    · rcases vb with ⟨x,ux,xr⟩|⟨_,be⟩
      · exact (no x ux).elim
      · exact V.1.eq_of_same_members a b (fun n=>iff_of_false (ae n) (be n))
  obtain ⟨A,ar⟩ := ZF.exists_range_of_setFunction V I ef.1 ef.2.1
  have af : Q.IsSetFunctionFromTo I E w A := ⟨ef.1,ef.2.1,fun i iw=>by
    obtain ⟨a,_,ia⟩ := ef.2.2 i iw
    exact ⟨a,(ar a).mpr ⟨i,ia⟩,ia⟩⟩
  refine ⟨A,⟨E,af,fun a aa=>by obtain ⟨i,ia⟩:=(ar a).mp aa; exact ⟨i,ef.input_mem_of_pairMember ia,ia⟩⟩,?_⟩
  intro i u b a iu ub read
  have ap := (pow a).mpr (fun n na=>((read n).mp na).1)
  exact (ar a).mpr ⟨i,(er i a).mpr ⟨fn.input_mem_of_pairMember iu,ap,u,iu,.inl ⟨b,ub,read⟩⟩⟩
#print axioms all_code_tables_countable
end UltimateL.RouteCol
