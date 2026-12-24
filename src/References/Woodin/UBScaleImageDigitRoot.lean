import UBScaleRichShell
import UBScaleImageGenericStep
import UBScaleS3Image
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w T κ δ Vδ α V d S P c R σ : M.Domain}
    {φ : Formula 1 3} {hc : φ.FreeClosed} {n} {v : Fin n → M.Domain}
    (h : SmallReflectedShell C w T κ δ Vδ (richShellSuite φ hc) v α V d S P c R σ)
    (transT : M.TransitiveSet T)
variable {Q Qr D U a₀ a b : M.Domain} (O : Cond_order_d M Q Qr Q)
    (qT : M.mem Q T) (qrT : M.mem Qr T) (wT : M.mem w T) (uT : M.mem U T)
    (aP : M.mem a₀ P) (aσ : Rd_entry_d a₀ a σ)
    (product : M.IsCartesianProduct I D w w)
    (pool : ∀ τ, M.mem τ U ↔ ∃ b, M.mem b Q ∧ Ck_bound_d Q b D τ)
variable {G : M.Domain → Prop} (gen : Generic_d M Q Qr Q G) (gb : G b)
local_alias "E" => extension_l M Z Q Qr Q G
local_alias "ZE" => preserves_zf_l O Z gen
variable (e : CheckedMap M E)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q Qr Q G t (e.map a))
    {x : E.Domain} (real : Fn0_d (e.map w) (e.map w) x)
set_option maxHeartbeats 1800000 in
include C h transT O qT qrT wT uT aP aσ product pool gen gb e ec real in
/-- All prerequisites of generic_branch_complete_l are generated in
the SAME actual small forcing extension. The actual old pool fixes
the chosen real name in the reflected shell. -/
theorem image_generic_root_digits_l (hw : M.IsOmega w) (sign : Bool)
    (answer : if sign then Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies (⟨fun i=>[e.map w,e.map a,x].get i,fun _=>e.map w⟩ : Env E 3) φ) :
    ∃ H : E.Domain, ∃ τ p : M.Domain,
      E.mem (e.map b) (e.map P) ∧ E.mem (e.map τ) (e.map P) ∧ E.mem (e.map p) (e.map P) ∧ E.mem (e.map p) H ∧
      (∀ p, E.mem p H → E.mem p (e.map Q)) ∧
      (∀ p a, E.mem p (e.map P) → E.mem a (e.map P) → E.mem p H →
        ∃ q, E.mem q (e.map P) ∧ Gh_step_d (e.map Q) (e.map Qr) H p a q) ∧
      (E.mem (e.map b) (e.map Q) ∧ Rd_entry_d (e.map p) (e.map b) (e.map Qr) ∧
        Nr_base_d (e.map P) (e.map Q) (e.map Qr) (e.map w) (e.map b) (e.map τ) (e.map p)) ∧
      S3_check_d (signedQueryForce_m φ sign) (e.map P) (e.map Q) (e.map Qr) (e.map w) (e.map a₀) (e.map b) (e.map τ) (e.map p) ∧
      (∀ i, E.mem i (e.map w) → ∃ q y, E.mem q (e.map P) ∧ E.mem q H ∧ Rd_entry_d i y x ∧
        Nr_edge_d (e.map P) (e.map Q) (e.map Qr) (e.map b) (e.map τ) i y q) ∧
      (∀ i y q r, E.mem i (e.map w) → E.mem y (e.map w) → E.mem q H → E.mem r H →
        Rd_entry_d r q (e.map Qr) → Nr_edge_d (e.map P) (e.map Q) (e.map Qr) (e.map b) (e.map τ) i y q →
        Nr_edge_d (e.map P) (e.map Q) (e.map Qr) (e.map b) (e.map τ) i y r) := by
  obtain ⟨τ,τU,name,value⟩ := normalized_name_pool_covers Z O gen gb e ec product pool real
  obtain ⟨p,t,gp,pb,ct,typed,force,rows⟩ := generic_signed_name_root Z O gen gb e ec value real φ hc sign answer
  have ground a := (gval_check_map_l O Z gen gb e.map ec a (e.map a)).mpr rfl
  obtain ⟨H,members,_⟩ := gen.value_set_l Z O e.map ground
  have inT q (gq : G q) : M.mem q T := transT Q qT q (gen.proper q gq).1
  have bQ := (gen.proper b gb).1
  have pQ := (gen.proper p gp).1
  have τT := transT U uT τ τU
  have fix y (eq : y=Q ∨ y=Qr ∨ y=w ∨ y=b ∨ y=τ ∨ y=p) : M.mem y T := by
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl
    exact qT
    exact qrT
    exact wT
    exact inT _ gb
    exact τT
    exact inT _ gp
  obtain ⟨base,root⟩ := richShell_root_l C h hw fix aP aσ ct typed sign force
  have memP y (yT : M.mem y T) : E.mem (e.map y) (e.map P) :=
    (image_member_l e.map e.inj e.full).mpr (h.seed y yT)
  have memQ y (gy : G y) : E.mem (e.map y) (e.map Q) :=
    (image_member_l e.map e.inj e.full).mpr (gen.proper y gy).1
  have memH y (gy : G y) : E.mem (e.map y) H := (members _).mpr ⟨y,gy,rfl⟩
  have rowRead i y q (iw : M.mem i w) (yw : M.mem y w) (gq : G q) :
      Nr_edge_d P Q Qr b τ i y q ↔ Nentry_d Q Qr Q b τ i y q := by
    apply richShell_row_l C h hw
    intro z cases
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact qT
    exact qrT
    exact inT _ gb
    exact τT
    exact transT w wT _ iw
    exact transT w wT _ yw
    exact inT _ gq
  refine ⟨H,τ,p,memP b (inT b gb),memP τ τT,memP p (inT p gp),memH p gp,
    ?_,?_,⟨memQ b gb,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 p b Qr).mp pb,
    (image_nr_base_l e.map e.inj e.full).mp base⟩,(image_s3_check_l e.map e.inj e.full (signedQueryForce_closed φ hc sign)).mp root,?_,?_⟩
  · intro p hp
    obtain ⟨q,gq,rfl⟩ := (members p).mp hp
    exact memQ q gq
  · exact fun p a pP aP pH=>image_generic_step_l Z ZE e O gen h.transitive (h.seed Q qT) members pP aP pH
  · intro i ih
    obtain ⟨i,iw,rfl⟩ := (e.full w i).mp ih
    obtain ⟨y,yω,iy⟩ := real.2.1 (e.map i) ((image_member_l e.map e.inj e.full).mpr iw)
    obtain ⟨y,yw,rfl⟩ := (e.full w y).mp yω
    obtain ⟨q,gq,row⟩ := rows i y iy
    exact ⟨e.map q,e.map y,memP q (inT q gq),memH q gq,iy,
      (image_nr_edge_l e.map e.inj e.full).mp ((rowRead i y q iw yw gq).mpr row)⟩
  · intro i y q r iw yw qH rH rq row
    obtain ⟨i,hi,rfl⟩ := (e.full w i).mp iw
    obtain ⟨y,hy,rfl⟩ := (e.full w y).mp yw
    obtain ⟨q,gq,rfl⟩ := (members q).mp qH
    obtain ⟨r,gr,rfl⟩ := (members r).mp rH
    have edge := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 r q Qr).mpr rq
    have below : Below_d M Q Qr Q r q := ⟨(gen.proper r gr).1,(gen.proper r gr).2,edge⟩
    obtain ⟨s,t,cs,ct,force⟩ := (rowRead i y q hi hy gq).mp ((image_nr_edge_l e.map e.inj e.full).mpr row)
    exact (image_nr_edge_l e.map e.inj e.full).mp ((rowRead i y r hi hy gr).mpr
      ⟨s,t,cs,ct,(rel_force_regular_l O Z name (check_name_l M (check_range_l M Z) bQ cs)
        (check_name_l M (check_range_l M Z) bQ ct)).1 q r (gen.proper q gq).1 below force⟩)

#print axioms image_generic_root_digits_l
end UltimateL.HODSeat.UBScaleSource
