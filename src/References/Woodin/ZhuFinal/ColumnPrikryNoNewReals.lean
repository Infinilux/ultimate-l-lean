import ColumnPrikryAllBits
import YesMetaZFC.Model.Forcing.Distributive.NoNewReals
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Prikry property plus countable completeness gives *actual*
no-new-subsets-of-omega for the set forcing quotient. No appeal to
external well-foundedness or general countable distributivity. -/
theorem prikry_no_new_reals {w F X U P L b v τ : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    {W x : Name_quot_l M P L P G} (bg : G b) (ck : Check_d M b w v)
    (vw : Qval_d M P L P G v W) (tx : Qval_d M P L P G τ x)
    (xsub : ∀ y,y ∈ x → y ∈ W) :
    ∃ A a,M.MemberSubset A w ∧ Check_d M b A a ∧ Qval_d M P L P G a x := by
  obtainₛ D,dr := ⟪p ∈ P | ∃ A,PrikryBitsDecided(w,P,L,b,τ,p,A)⟫
  have d : Dense_d M P L P (fun q=>M.mem q D) b := by
    intro q qb
    obtain ⟨t,C,qt,ct⟩ := (pc q).mp qb.1
    obtain ⟨V,p,A,vt,vc,pv,dec⟩ := prikry_all_bits_pure Z hw dc space ult cc O ct pc order
      (gen.proper b bg).1 (qval_name_l tx)
    have pp := (pc p).mpr ⟨t,V,pv,vt⟩
    exact ⟨p,⟨pp,fun e=>KP.mem_irrefl_d K P (e ▸ pp),
      (order p q).mpr ⟨pp,qb.1,t,V,t,C,pv,qt,fun _ h=>h,vc⟩⟩,(dr p).mpr ⟨pp,A,dec⟩⟩
  obtain ⟨p,pg,pd⟩ := gen.meets b bg D d
  obtain ⟨pp,A,dec⟩ := (dr p).mp pd
  obtain ⟨a,ca,an,_⟩ := zf_check_l M Z (gen.proper b bg).1 A
  obtain ⟨y,ay⟩ := name_value_l (R:=L) (z:=P) (U:=G) an
  have eq : y=x := by
    apply (extension_ext_l O Z gen).eq_of_same_members
    intro u
    constructor
    · intro uy
      obtain ⟨i,s,ia,cs,sv⟩ := (check_val_mem_l O Z gen ca ay bg).mp uy
      have hm := (dec.2 i (dec.1 i ia) s cs).1 ia
      exact (qval_mem_forcing_l O Z gen sv tx).mp ⟨p,pg,hm⟩
    · intro ux
      obtain ⟨i,s,iw,cs,su⟩ := (check_val_mem_l O Z gen ck vw bg).mp (xsub u ux)
      by_cases ia : M.mem i A
      · exact (check_val_mem_l O Z gen ca ay bg).mpr ⟨i,s,ia,cs,su⟩
      · have neg := (prikry_negmem_iff Z).mp ((dec.2 i iw s cs).2 ia)
        have hn := (generic_neg_l O Z gen (mem_force_defined_l M Z.1 P L P s τ)
          (regular_mem_l O s τ).1).mp ⟨p,pg,neg⟩
        exact (hn ((qval_mem_forcing_l O Z gen su tx).mpr ux)).elim
  exact ⟨A,a,dec.1,ca,eq ▸ ay⟩

#print axioms prikry_no_new_reals
end UltimateL.RouteCol
