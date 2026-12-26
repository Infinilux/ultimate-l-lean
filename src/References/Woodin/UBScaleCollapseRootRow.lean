import UBScaleCollapseQueries
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω X N B F j c R d S : M.Domain}
    (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (dst : Smem_d I d B S) (tb : M.TransitiveSet B)
    (iso : Mc_iso_d N B F)
    (back : ∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F)
    (emb : Smap_d I ω d c B X j) (sub : M.MemberSubset N X)
variable {Q T Q' T' b τ p b' τ' p' : M.Domain}
    (qF : Rd_entry_d Q Q' F) (tF : Rd_entry_d T T' F)
    (bb : Rd_entry_d b b' F) (ττ : Rd_entry_d τ τ' F) (pp : Rd_entry_d p p' F)
local_alias "L" => smdl_structure_l I (R:=R) src.1.2.1

include Z hw src tr dst tb iso back emb sub qF tF bb ττ pp in
theorem collapse_named_base (ωω : Rd_entry_d ω ω F)
    (base : Nr_base_d X Q T ω b τ p) :
    shellSat B shellName_m (fun i=>[Q',τ'].get i) := by
  let mk (u u' : M.Domain) (h : Rd_entry_d u u' F) : L.Domain := ⟨u,sub u (iso.function.bound_l h).1⟩
  have name : shellSat X shellName_m (fun i=>[Q,τ].get i) :=
    nr_base_name_shellSat Z src tr (mk Q Q' qF) (mk T T' tF) (mk ω ω ωω)
      (mk b b' bb) (mk τ τ' ττ) (mk p p' pp) base
  have a2 : ∀ i : Fin 2, Rd_entry_d ([Q,τ].get i) ([Q',τ'].get i) F :=
    Fin.cases qF (Fin.cases ττ (fun i=>i.elim0))
  exact (collapse_relative Z hw src tr dst tb iso back emb shellName_m shellName_closed
    (fun i=>[Q,τ].get i) (fun i=>[Q',τ'].get i)
    (fun i=>sub _ (iso.function.bound_l (a2 i)).1) a2).mpr name

include Z hw src tr dst tb iso back emb sub qF tF bb ττ pp in
theorem collapse_signed_root {a₀ a₀' : M.Domain} (aF : Rd_entry_d a₀ a₀' F)
    (ωω : Rd_entry_d ω ω F) {φ : Formula 1 7} (hc : φ.FreeClosed)
    (root : S3_check_d φ X Q T ω a₀ b τ p) :
    shellSat B φ (fun i=>[Q',T',ω,a₀',b',τ',p'].get i) := by
  have signed : shellSat X φ (fun i=>[Q,T,ω,a₀,b,τ,p].get i) := (s3_root_shellSat hc).mp root
  have a7 : ∀ i : Fin 7, Rd_entry_d ([Q,T,ω,a₀,b,τ,p].get i) ([Q',T',ω,a₀',b',τ',p'].get i) F :=
    Fin.cases qF (Fin.cases tF (Fin.cases ωω (Fin.cases aF (Fin.cases bb
      (Fin.cases ττ (Fin.cases pp (fun k=>k.elim0)))))))
  have in7 (i : Fin 7) : M.mem ([Q,T,ω,a₀,b,τ,p].get i) X := sub _ (iso.function.bound_l (a7 i)).1
  exact (collapse_relative Z hw src tr dst tb iso back emb φ hc
    (fun i=>[Q,T,ω,a₀,b,τ,p].get i) (fun i=>[Q',T',ω,a₀',b',τ',p'].get i) in7 a7).mpr signed

include Z hw src tr dst tb iso back emb sub qF tF bb ττ pp in
theorem collapse_digit_row {i y : M.Domain}
    (ii : Rd_entry_d i i F) (yy : Rd_entry_d y y F)
    (digit : Nr_edge_d X Q T b τ i y p) :
    shellSat B shellRow_m (fun l=>[Q',T',b',τ',i,y,p'].get l) := by
  let mk (u u' : M.Domain) (h : Rd_entry_d u u' F) : L.Domain := ⟨u,sub u (iso.function.bound_l h).1⟩
  have row : shellSat X shellRow_m (fun l=>[Q,T,b,τ,i,y,p].get l) :=
    (nr_digit_shellSat Z src tr (mk Q Q' qF) (mk T T' tF) (mk b b' bb) (mk τ τ' ττ)
      (mk i i ii) (mk y y yy) (mk p p' pp)).mp digit
  have rows : ∀ l : Fin 7, Rd_entry_d ([Q,T,b,τ,i,y,p].get l) ([Q',T',b',τ',i,y,p'].get l) F :=
    Fin.cases qF (Fin.cases tF (Fin.cases bb (Fin.cases ττ (Fin.cases ii (Fin.cases yy
      (Fin.cases pp (fun k=>k.elim0)))))))
  exact (collapse_relative Z hw src tr dst tb iso back emb shellRow_m shellRow_closed
    (fun k=>[Q,T,b,τ,i,y,p].get k) (fun k=>[Q',T',b',τ',i,y,p'].get k)
    (fun i=>sub _ (iso.function.bound_l (rows i)).1) rows).mpr row

#print axioms collapse_named_base
#print axioms collapse_signed_root
#print axioms collapse_digit_row
end UltimateL.HODSeat.UBScaleSource
