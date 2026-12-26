import UBDerivedLevySliceBirthReplace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
set_option maxHeartbeats 8500000
include Z in
/-- Factor one actual bounded old stage above the first prefix.
The residual generic is exactly the restriction of the already
chosen full residual generic, by the literal checked condition rows. -/
theorem zhu_prefix_stage_factor {w lam K α D P R Q T A U B C Pβ Rβ Aβ Uβ:M.Domain}
    (hw:M.IsOmega w)
    (whole:ZhuLevySlice Z w lam K lam P R)
    (low:ZhuLevySlice Z w lam K α Q T)
    (high:ZhuLevySlice Z w lam K D A U)
    (small:ZhuLevySlice Z w lam K B Pβ Rβ)
    (rest:ZhuLevySlice Z w lam K C Aβ Uβ)
    (sub:M.MemberSubset B lam)(pt:∀ξ,M.mem ξ B↔M.mem ξ α∨M.mem ξ C)
    (dj:∀ξ,M.mem ξ α→¬M.mem ξ C)(hc:M.MemberSubset C D)
    {G:M.Domain→Prop}(g:Generic_d M P R P G)
    (hg:Generic_d M Q T Q (fun p=>M.mem p Q∧G p))
    (j:FullMap M (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)))
    (jg:∀a,Gval_d M Q T Q (fun p=>M.mem p Q∧G p) a (j.map a))
    {Jg:(extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)).Domain→Prop}
    (kg:Generic_d (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)) (j.map A) (j.map U) (j.map A) Jg)
    (tread:∀p,M.mem p A→(Jg (j.map p)↔G p)):
    let H:=fun p=>M.mem p Pβ∧G p
    let E:=extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)
    let ZE:=preserves_zf_l (low.poset Z) Z hg
    let Jβ:=fun p=>E.mem p (j.map Aβ) ∧ Jg p
    ∃ _gs:Generic_d M Pβ Rβ Pβ H,
    ∃ _ks:Generic_d E (j.map Aβ) (j.map Uβ) (j.map Aβ) Jβ,
      Miso_over_d (extension_l M Z Pβ Rβ Pβ H)
        (extension_l E ZE (j.map Aβ) (j.map Uβ) (j.map Aβ) Jβ)
        (Gval_d M Pβ Rβ Pβ H) (fun a=>Gval_d E (j.map Aβ) (j.map Uβ) (j.map Aβ) Jβ (j.map a)):=by
  let H:=fun p=>M.mem p Pβ∧G p
  let E:=extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)
  let ZE:=preserves_zf_l (low.poset Z) Z hg
  let Jβ:=fun p=>E.mem p (j.map Aβ)∧Jg p
  obtain ⟨gs,_,_,_⟩:=zhu_levy_slice_stage Z hw sub small whole g
  have sl:M.MemberSubset Q Pβ:=zhu_slice_sub_conditions Z low small (fun ξ h=>(pt ξ).mpr (.inl h))
  have sr:M.MemberSubset Aβ Pβ:=zhu_slice_sub_conditions Z rest small (fun ξ h=>(pt ξ).mpr (.inr h))
  have sh:M.MemberSubset Aβ A:=zhu_slice_sub_conditions Z rest high hc
  have eq0:(fun p=>M.mem p Q∧H p)=(fun p=>M.mem p Q∧G p):=funext fun p=>propext
    ⟨fun ⟨h,_,v⟩=>⟨h,v⟩,fun ⟨h,v⟩=>⟨h,sl _ h,v⟩⟩
  have step:=zhu_levy_slice_partition Z hw small low rest pt dj gs
  rw [eq0] at step
  obtain ⟨_,j0,jg0,J0,k0,rows,iso⟩:=step
  have jj: j0=j:=by
    have eq: j0.map=j.map:=funext fun a=>Gval_d.unique_l (low.poset Z) Z hg (jg0 a) (jg a)
    cases j0; cases j; cases eq; rfl
  subst j0
  have eqJ:J0=Jβ:=funext fun p=>propext
    ⟨fun h=>by
      obtain ⟨a,ap,rfl⟩:=(j.full Aβ p).mp (k0.proper p h).1
      exact ⟨j.mem.mpr ap,(tread a (sh _ ap)).mpr ((rows a ap).mp h).2⟩,
      fun ⟨hp,h⟩=>by
        obtain ⟨a,ap,rfl⟩:=(j.full Aβ p).mp hp
        exact (rows a ap).mpr ⟨sr _ ap,(tread a (sh _ ap)).mp h⟩⟩
  rw [eqJ] at iso
  have kk:Generic_d E (j.map Aβ) (j.map Uβ) (j.map Aβ) Jβ:=eqJ ▸ k0
  exact ⟨gs,kk,iso⟩
#print axioms zhu_prefix_stage_factor
end UltimateL.RouteCol
