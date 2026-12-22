import UltimateL_CountableSealing
import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.Stationary.FullTowerSetlike

/-! Ground refinements in the raw tower quotient, and the restriction
of its collapsed constant map to an arbitrary ground set. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Maximality
universe u
variable {M : Structure.{u}}

/-- Completeness for families with a specified index set. All graphs
are sets of the model, including when the model is nonstandard. -/
def CompleteOn (T μ : M.Domain) : Prop :=
  ∀ F, Fn0_d (M := M) T μ F → ∃ B, M.mem B μ ∧
    ∀ i Y, Rd_entry_d (M := M) i Y F → M.MemberSubset B Y

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
variable (a : CountablePresentation CM order g)

/-- Every member of j(μ) contains j(B) for one B in μ. This uses
completeness only on actual conditions in the generic. No closure of
the model under externally given families is needed. -/
theorem ground_core {μ : M.Domain} (complete : ∀ p, J p → CompleteOn (M := M) p μ)
    {Y : N.Domain} (hy : N.mem Y (a.j μ)) :
    ∃ B, M.mem B μ ∧ N.MemberSubset (a.j B) Y := by
  obtain ⟨r,cr,er⟩ := a.image μ
  rw [← er] at hy
  revert hy
  refine Quotient.inductionOn Y (fun s hs => ?_)
  obtain ⟨t,eq,ft⟩ := ft_bounded_representative_l Z (B := μ) (r := r) (s := s)
    (fun i y x edge hxy => by
      have h := r.function.2 i y μ edge (cr i ((r.domain i).mpr ⟨y,edge⟩))
      exact h ▸ hxy) hs
  change ∃ B, M.mem B μ ∧ N.MemberSubset (a.j B) (ft_class_l Z order g s)
  rw [(ft_class_eq_l Z order g s t).mpr eq]
  obtain ⟨B,hB,sub⟩ := complete t.condition t.generic t.graph
    (fn0_of_function_l (ZF.modelsKP Z) ft)
  refine ⟨B,hB,?_⟩
  obtain ⟨b,cb,eb⟩ := a.image B
  rw [← eb]
  intro z
  refine Quotient.inductionOn z (fun v hv => ?_)
  obtain ⟨p,gp,pv,pb,read⟩ := (ft_class_member_l Z order g v b).mp hv
  obtain ⟨q,gq,qp,qt⟩ := g.directed p t.condition gp t.generic
  have le := ((order q p).mp qp).2.2
  have lt := ((order q t.condition).mp qt).2.2
  refine (ft_class_member_l Z order g v t).mpr
    ⟨q,gq,ft_le_trans_l Z.1 le pv,lt,fun u hu => ?_⟩
  obtain ⟨_,_,_,hY,_,trace⟩ := le
  obtain ⟨k,hk,cap⟩ := trace u hu
  obtain ⟨x,y,vx,by',xy⟩ := read k hk
  have ey := b.eval_unique_l I Z.1 by' (cb.eval_l Z pb hk)
  subst y
  obtain ⟨d,td⟩ := t.eval_total_l I Z.1 lt hu
  obtain ⟨i,hi,edge⟩ := td
  exact ⟨x,d,by
    exact (v.eval_trace_l I (ft_le_read_l Z.1 hY v.union pv).1 cap).mpr vx,⟨i,hi,edge⟩,sub i d edge x xy⟩

variable (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I w V P)
local_alias "O" => ct_order_l Z carrier order
local_alias "ZD" => preserves_zf_l O Z g

include hw wd rank carrier in
/-- An actual graph in the forcing extension, on any checked set T. -/
theorem restriction (T : M.Domain) :
    ∃ H, Fn0_d (M := D) (a.e.map T) (a.i.map (a.j T)) H ∧
      ∀ x, M.mem x T → Rd_entry_d (M := D) (a.e.map x) (a.i.map (a.j x)) H := by
  let refines := Ct_carrier_d.refines_l I carrier
  have points (p : M.Domain) (hp : J p) : ∃ z, M.mem z p := by
    obtain ⟨_,_,_,_,stat⟩ := refines.valid p (g.proper p hp).1
    exact stat.2.2.1
  obtain ⟨θ,W,jW,dθ,reg,rW,image,ht,_⟩ :=
    ct_rank_pair_cover_l CM hw wd carrier order g (a.j T) (a.j T)
  obtain ⟨A,q,C,L,S,f,qu,is,fw,bk⟩ := ct_rank_collapse_l CM hw wd rank carrier order g
    a.e.map a.e.inj a.e.full a.ground dθ reg rW image
  have tr := ct_image_transitive_l CM hw rank carrier order g (v_transitive_l I rW) image
  have tW := (ft_image_member_l Z order g points (a.image T) image).mp ht
  obtain ⟨d,gd⟩ := g.inhabited
  obtain ⟨dV,_,_,unD,_⟩ := refines.valid d (g.proper d gd).1
  have dW := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset dθ) d dV
  obtain ⟨H,h,reads⟩ := ct_constant_table_l CM order g a.e.map ZD a.e.inj a.e.full
    reg.isLimitOrdinal rW tW dW gd unD qu is
  have row x y (xy : Rd_entry_d (M := D) (a.e.map x) y H) : a.i.map (a.j x) = y := by
    obtain ⟨p,ip,py⟩ := reads x y xy
    rw [(ft_image_eq_l Z order g points (a.image x) ip).mpr rfl]
    exact (a.copy p).unique_l CM order g a.e.map ZD
      ⟨θ,W,jW,A,q,C,L,S,f,rW,image,tr,qu,is,fun p hp => (fw p hp).imp fun _ hx => hx.2,bk,py⟩
  refine ⟨H,h.retarget_l ?_,fun x hx => ?_⟩
  · intro x y xy
    obtain ⟨z,hz,rfl⟩ := (a.e.full T x).mp (h.bound_l xy).1
    rw [← row z y xy]
    exact a.i.mem.mpr ((ft_image_member_l Z order g points (a.image z) (a.image T)).mpr hz)
  · obtain ⟨y,_,xy⟩ := h.2.1 _ (a.e.mem.mpr hx)
    rw [row x y xy]
    exact xy

end UltimateL.Sealing.Measure
