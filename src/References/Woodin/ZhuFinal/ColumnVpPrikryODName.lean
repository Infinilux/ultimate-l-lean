import ColumnVpPrikryVoteDecides
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- For a genuinely OD name, the pure vote determines a ground
HOD subset independent of the possibly non-OD enumeration of α.
The generic-valuation identity is actual quotient equality. -/
theorem prikry_od_counted_name {w F X U P L b τ t C α E O : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (order0 : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (bp : M.mem b P) (nt : Name_d M P τ)
    (ef : M.IsSetFunctionFromTo J E w α) (eo : M.IsSetSurjectiveOnto J E w α)
    (oa : M.IsOrdinal α) (of' : Ob_d O F) (ox : Ob_d O X) (ou : Ob_d O U)
    (op : Ob_d O P) (ol : Ob_d O L) (ob : Ob_d O b) (ot : Ob_d O τ)
    (os : Ob_d O t) (oc : Ob_d O C) :
    ∃ V p Y,MathiasTree Z w F X U t V ∧ M.MemberSubset V C ∧ KPair_d M p t V ∧
      M.MemberSubset Y α ∧ Hb_d O Y ∧
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p→G b→
        ∀ v,Check_d M b α v→
        ∀ W x : Name_quot_l M P L P G,
        Qval_d M P L P G v W→Qval_d M P L P G τ x→
        (∀ y,y∈x→y∈W)→∃ a,Check_d M b Y a∧Qval_d M P L P G a x := by
  obtain ⟨Y,yo,vote⟩ := prikry_pure_vote_od Z (ob_ordinal_l Z O (hw.isOrdinal K)) of' ox ou op ol ob ot os oc
    (ob_ordinal_l Z O oa)
  obtain ⟨V,p,vt,vc,pv,dec⟩ := prikry_counted_vote_decides Z hw dc space ult cc order0 ct pc order
    bp nt ef eo vote
  refine ⟨V,p,Y,vt,vc,pv,dec.1,ha_of_members_l Z (oa_bracket_l.mpr yo)
    (fun i iy=>ha_ordinal_l Z false O (oa.mem (dec.1 i iy))),?_⟩
  intro G gen pg bg v ck W x vw tx xsub
  obtain ⟨a,ca,an,_⟩ := zf_check_l M Z bp Y
  obtain ⟨y,ay⟩ := name_value_l (R:=L) (z:=P) (U:=G) an
  have eq : y=x := by
    apply (extension_ext_l order0 Z gen).eq_of_same_members
    intro u
    constructor
    · intro uy
      obtain ⟨i,s,ia,cs,sv⟩ := (check_val_mem_l order0 Z gen ca ay bg).mp uy
      have hm := (dec.2 i (dec.1 i ia) s cs).1 ia
      exact (qval_mem_forcing_l order0 Z gen sv tx).mp ⟨p,pg,hm⟩
    · intro ux
      obtain ⟨i,s,iw,cs,su⟩ := (check_val_mem_l order0 Z gen ck vw bg).mp (xsub u ux)
      by_cases ia : M.mem i Y
      · exact (check_val_mem_l order0 Z gen ca ay bg).mpr ⟨i,s,ia,cs,su⟩
      · have neg := (prikry_negmem_iff Z).mp ((dec.2 i iw s cs).2 ia)
        have hn := (generic_neg_l order0 Z gen (mem_force_defined_l M Z.1 P L P s τ)
          (regular_mem_l order0 s τ).1).mp ⟨p,pg,neg⟩
        exact (hn ((qval_mem_forcing_l order0 Z gen su tx).mpr ux)).elim
  exact ⟨a,ca,eq ▸ ay⟩

#print axioms prikry_od_counted_name
end UltimateL.RouteCol
