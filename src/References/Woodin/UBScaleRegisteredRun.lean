import UBScaleS3RootTree
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem registered_global_run {ω X N Q T e f u v : M.Domain}
    (hw : M.IsOmega ω) (O : Cond_order_d M Q T Q)
    (fe : Fn0_d ω X e) (range : M.IsRangeOf I N e)
    (ff : Fn0_d ω Q f) (fu : Fn0_d ω ω u) (fv : Fn0_d ω ω v)
    (run : Gn_at_d Q T ω e f u) (registered : Rg_d e f v) :
    ∃ D H, Gset_d Q T Q D H ∧
      (∀ i p, Rd_entry_d i p f → M.mem p N ∧ M.mem p H) ∧
      (∃ p, M.mem p N ∧ M.mem p H) ∧
      (∀ p q, M.mem p N → M.mem q N → M.mem p H → M.mem q H →
        ∃ r, M.mem r N ∧ M.mem r H ∧ Entry_d M r p T ∧ Entry_d M r q T) ∧
      (∀ D, M.mem D N → Dense_set_d M Q T Q D → ∃ p, M.mem p N ∧ M.mem p H ∧ M.mem p D) := by
  obtain ⟨N',D,H,rng,dense,filter,gen,directed⟩ := gn_run_filter_l Z hw O fe ff fu run
  have eq := range.eq Z.1 rng
  subst N'
  have accepted i p (ip : Rd_entry_d i p f) : M.mem p N ∧ M.mem p H := by
    obtain ⟨k,_,ik⟩ := fv.2.1 i (ff.bound_l ip).1
    exact ⟨(range p).mpr ⟨k,registered i k p ik ip⟩,
      (filter p).mpr ⟨(ff.bound_l ip).2,i,p,ip,O.refl p (ff.bound_l ip).2⟩⟩
  refine ⟨D,H,gen,accepted,?_,?_,?_⟩
  · obtain ⟨o,_,ho⟩ := hw.1.1
    obtain ⟨p,_,op⟩ := ff.2.1 o ho
    exact ⟨p,accepted o p op⟩
  · intro p q _ _ ph qh
    obtain ⟨i,r,ir,rp,rq⟩ := directed p q ph qh
    exact ⟨r,(accepted i r ir).1,(accepted i r ir).2,rp,rq⟩
  · intro E EN denseE
    obtain ⟨i,iE⟩ := (range E).mp EN
    obtain ⟨k,kω,ik⟩ := fu.2.1 i (fe.bound_l iE).1
    obtain ⟨p,_,kp⟩ := ff.2.1 k kω
    exact ⟨p,(accepted k p kp).1,(accepted k p kp).2,
      run.hits i k E p (fe.bound_l iE).1 kω iE ik kp denseE⟩

#print axioms registered_global_run
end UltimateL.HODSeat.UBScaleSource
