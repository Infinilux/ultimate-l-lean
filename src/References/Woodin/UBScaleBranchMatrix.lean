import UBScaleCollapseFilterImage
import UBScaleCollapseRootRow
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
    (emb : Smap_d I ω d c B X j)
    (sub : M.MemberSubset N X)
    (allNat : M.MemberSubset ω N) (ωN : M.mem ω N)
variable {Q T a₀ Q' T' a₀' H H' e f x u v w : M.Domain}
    (qF : Rd_entry_d Q Q' F) (tF : Rd_entry_d T T' F) (aF : Rd_entry_d a₀ a₀' F)
    (filter : Gset_d Q T Q X H)
    (imageH : ∀ p p', Rd_entry_d p p' F → (M.mem p H ↔ M.mem p' H'))
    (fe : Fn0_d ω N e) (ff : Fn0_d ω Q f) (fx : Fn0_d ω ω x)
    (fu : Fn0_d ω ω u) (fv : Fn0_d ω ω v) (fw : Fn0_d ω ω w)
    (fN : ∀ i p, Rd_entry_d i p f → M.mem p N)
    (fH : ∀ i p, Rd_entry_d i p f → M.mem p H)
    (run : Nr_at_d ω X Q T ω e f x u v w)

include Z hw iso allNat tb in
theorem collapse_nat_l {i : M.Domain} (hi : M.mem i ω) :
    Rd_entry_d i i F := by
  obtain ⟨i',_,ii⟩ := iso.function.2.1 i (allNat i hi)
  have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) allNat hi
    (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tb ii)
  exact eq.symm ▸ ii

include Z hw iso allNat ωN tb in
theorem collapse_omega_l : Rd_entry_d ω ω F := by
  obtain ⟨w',_,ww⟩ := iso.function.2.1 ω ωN
  have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) allNat (fun _ h=>h)
    (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tb ww)
  exact eq.symm ▸ ww

set_option maxHeartbeats 600000
include Z hw src tr dst tb iso back emb sub allNat ωN qF tF aF imageH fe ff fu fv fw fN fH run in
/-- A genuine signed infinite name-tree run yields one fixed collapsed
name, root sign and the precise positive digit witnesses, in the actual
image filter. No change of reals or name between the tests is allowed. -/
theorem collapse_positive_matrix (φ : Formula 1 7) (hc : φ.FreeClosed)
    (root : S3_at_d φ X Q T ω a₀ ω e f v w) :
    ∃ b τ p b' τ' p', Rd_entry_d b b' F ∧ Rd_entry_d τ τ' F ∧ Rd_entry_d p p' F ∧
      M.mem b Q ∧ M.mem p Q ∧
      M.mem p' H' ∧ Rd_entry_d p' b' T' ∧
      shellSat B φ (fun i=>[Q',T',ω,a₀',b',τ',p'].get i) ∧
      shellSat B shellName_m (fun i=>[Q',τ'].get i) ∧
      ∀ i y, M.mem i ω → M.mem y ω → Rd_entry_d i y x →
        ∃ q', M.mem q' H' ∧ shellSat B shellRow_m (fun l=>[Q',T',b',τ',i,y,q'].get l) := by
  obtain ⟨o,empty,ho⟩ := hw.1.1
  obtain ⟨a,ha,oa⟩ := fv.2.1 o ho
  obtain ⟨c,hc',oc⟩ := fw.2.1 o ho
  obtain ⟨b,bN,ab⟩ := fe.2.1 a ha
  obtain ⟨τ,τN,cτ⟩ := fe.2.1 c hc'
  obtain ⟨p,pQ,op⟩ := ff.2.1 o ho
  obtain ⟨bQ,pb,base⟩ := run.root o a c p b τ ho ha hc' empty oa oc ab cτ op
  obtain ⟨b',_,bb⟩ := iso.function.2.1 b bN
  obtain ⟨τ',_,ττ⟩ := iso.function.2.1 τ τN
  obtain ⟨p',_,pp⟩ := iso.function.2.1 p (fN o p op)
  have ωω := collapse_omega_l Z hw tb iso allNat ωN
  have signed' := collapse_signed_root Z hw src tr dst tb iso back emb sub qF tF bb ττ pp aF ωω hc
    (root o a c p b τ ho ha hc' empty oa oc ab cτ op)
  have name' := collapse_named_base Z hw src tr dst tb iso back emb sub qF tF bb ττ pp ωω base
  have pH' := (imageH p p' pp).mp (fH o p op)
  have pb' := (collapse_entry_iff Z hw src tr dst tb iso back emb sub pp bb tF).mpr pb
  refine ⟨b,τ,p,b',τ',p',bb,ττ,pp,bQ,pQ,pH',pb',signed',name',?_⟩
  intro i y hi hy iy
  obtain ⟨a',a'ω,ia⟩ := fv.2.1 i hi
  obtain ⟨c',c'ω,ic⟩ := fw.2.1 i hi
  have ia' : Rd_entry_d i a v := (run.base_index i o a' a hi ho ia oa) ▸ ia
  have ic' : Rd_entry_d i c w := (run.name_index i o c' c hi ho ic oc) ▸ ic
  obtain ⟨k,hk,ik⟩ := fu.2.1 i hi
  obtain ⟨q,qQ,kq⟩ := ff.2.1 k hk
  have digit := run.digits i k a c y q b τ hi hk ha hc' iy ik kq ia' ic' ab cτ
  obtain ⟨q',_,qq⟩ := iso.function.2.1 q (fN k q kq)
  have ii := collapse_nat_l Z hw tb iso allNat hi
  have yy := collapse_nat_l Z hw tb iso allNat hy
  exact ⟨q',(imageH q q' qq).mp (fH k q kq),
    collapse_digit_row Z hw src tr dst tb iso back emb sub qF tF bb ττ qq ii yy digit⟩

#print axioms collapse_nat_l
#print axioms collapse_omega_l
#print axioms collapse_positive_matrix
end UltimateL.HODSeat.UBScaleSource
