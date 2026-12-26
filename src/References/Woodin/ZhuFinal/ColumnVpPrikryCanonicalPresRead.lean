import ColumnVpPrikryMasterMeets
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

include Z in
theorem prikry_decided_name_value {P L b τ p α Y : M.Domain}
    {G : M.Domain→Prop} (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (dec : PrikryBitsDecided (M:=M) α P L b τ p Y) (pg : G p) (bg : G b)
    {v : M.Domain} (ck : Check_d M b α v)
    {W x : Name_quot_l M P L P G}
    (vw : Qval_d M P L P G v W) (tx : Qval_d M P L P G τ x)
    (xsub : ∀ y,y∈x→y∈W) :
    ∃ a,Check_d M b Y a∧Qval_d M P L P G a x := by
  obtain ⟨a,ca,an,_⟩ := zf_check_l M Z (gen.proper b bg).1 Y
  obtain ⟨y,ay⟩ := name_value_l (R:=L) (z:=P) (U:=G) an
  have eq : y=x := by
    apply (extension_ext_l O Z gen).eq_of_same_members
    intro u
    constructor
    · intro uy
      obtain ⟨i,s,ia,cs,sv⟩ := (check_val_mem_l O Z gen ca ay bg).mp uy
      exact (qval_mem_forcing_l O Z gen sv tx).mp ⟨p,pg,(dec.2 i (dec.1 i ia) s cs).1 ia⟩
    · intro ux
      obtain ⟨i,s,iw,cs,su⟩ := (check_val_mem_l O Z gen ck vw bg).mp (xsub u ux)
      by_cases ia : M.mem i Y
      · exact (check_val_mem_l O Z gen ca ay bg).mpr ⟨i,s,ia,cs,su⟩
      · have neg := (prikry_negmem_iff Z).mp ((dec.2 i iw s cs).2 ia)
        have hn := (generic_neg_l O Z gen (mem_force_defined_l M Z.1 P L P s τ)
          (regular_mem_l O s τ).1).mp ⟨p,pg,neg⟩
        exact (hn ((qval_mem_forcing_l O Z gen su tx).mpr ux)).elim
  exact ⟨a,ca,eq ▸ ay⟩

include Z in
theorem prikry_canonical_preservation_read {P L b g p α O H a v h τ Y : M.Domain}
    (order0 : Cond_order_d M P L P)
    (hr : PrikryGroundODCut (M:=M) O α H)
    (ca : Check_d M b O a) (cv : Check_d M b α v) (ch : Check_d M b H h)
    (nt : Name_d M P τ)
    (law : PrikryFormulaName prikryOutsideFormula P L b α (⟨fun i=>[a,g,v,h].get i,fun _=>P⟩ : Env M 4) τ)
    (Yod : Ob_d O Y) (oa : M.IsOrdinal α)
    (dec : PrikryBitsDecided (M:=M) α P L b τ p Y)
    {G : M.Domain→Prop} (gen : Generic_d M P L P G) (pg : G p) (bg : G b)
    (e : FullMap M (extension_l M Z P L P G))
    (checks : ∀ a s,Check_d M b a s→Qval_d M P L P G s (e.map a))
    {g' : Name_quot_l M P L P G} (gv : Qval_d M P L P G g g')
    {q : Name_quot_l M P L P G} (qp : KPair_d (extension_l M Z P L P G) q (e.map O) g')
    {y : Name_quot_l M P L P G} (ys : (extension_l M Z P L P G).MemberSubset y (e.map α))
    (yo : Ob_d (M:=extension_l M Z P L P G) q y) :
    ∃Y', M.MemberSubset Y' α∧Hb_d O Y'∧e.map Y'=y := by
  let N := extension_l M Z P L P G
  let W := preserves_zf_l order0 Z gen
  have yh : N.mem y (e.map H) := by
    by_cases yes : N.mem y (e.map H)
    · exact yes
    · exfalso
      obtain ⟨z,pick⟩ := prikry_outside_pick W (O:=e.map O) (g:=g') (α:=e.map α) (H:=e.map H)
        ⟨y,ys,yes,q,qp,yo⟩
      obtain ⟨x,tx⟩ := name_value_l (R:=L) (z:=P) (U:=G) nt
      let f : Env N 4 := ⟨fun i=>[e.map O,g',e.map α,e.map H].get i,fun _=>g'⟩
      have vals : ∀ i : Fin 4,Qval_d M P L P G ([a,g,v,h].get i) (f.bound i) :=
        Fin.cases (checks O a ca) (Fin.cases gv (Fin.cases (checks α v cv) (Fin.cases (checks H h ch) (fun i=>i.elim0))))
      have read := prikry_formula_name_read Z prikryOutsideFormula_closed order0 gen
        (⟨fun i=>[a,g,v,h].get i,fun _=>P⟩ : Env M 4) f vals law tx
      have hit u : Formula.satisfies (⟨Surface.sp_cons u f.bound,f.free⟩ : Env N 5) prikryOutsideFormula↔
          PrikryOutsideBit W u (e.map O) g' (e.map α) (e.map H) :=
        prikryOutsideFormula_read W _
      have same : x=z := W.1.eq_of_same_members _ _ fun u=>by
        constructor
        · intro ux
          obtain ⟨i,s,ia,ck,sv,uh⟩ := (read u).mp ux
          obtain ⟨z',zp,uz'⟩ := (hit u).mp uh
          exact prikry_outside_unique W zp pick ▸ uz'
        · intro uz
          obtain ⟨i,ia,rfl⟩ := (e.full α u).mp (pick.1 u uz)
          obtain ⟨s,ck,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 i
          exact (read (e.map i)).mpr ⟨i,s,ia,ck,checks i s ck,(hit (e.map i)).mpr ⟨z,pick,uz⟩⟩
      obtain ⟨s,ck,sv⟩ := prikry_decided_name_value Z order0 gen dec pg bg cv (checks α v cv) tx
        (fun u ux=>pick.1 u (same ▸ ux))
      have eq : e.map Y=x := qval_unique_l (checks Y s ck) sv
      exact pick.2.1 (same ▸ (eq ▸ e.mem.mpr ((hr Y).mpr ⟨dec.1,Yod⟩)))
  obtain ⟨Y',Y'H,rfl⟩ := (e.full H y).mp yh
  obtain ⟨sub,od⟩ := (hr Y').mp Y'H
  exact ⟨Y',sub,ha_of_members_l Z (oa_bracket_l.mpr od) (fun i iy=>ha_ordinal_l Z false O (oa.mem (sub i iy))),rfl⟩

#print axioms prikry_canonical_preservation_read
end UltimateL.RouteCol
