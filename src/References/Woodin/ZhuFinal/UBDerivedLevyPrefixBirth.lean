import UBDerivedLevyPrefixBirthAt
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M X:Structure.{0}} (Z:M.Models ZF)(ZX:X.Models ZF)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
include Z ZX in
/-- The genuine initial-stage factor preserves the full symmetric
bounded-real union. Both directions use cofinal actual old prefixes
and the literal residual restrictions. -/
theorem zhu_prefix_birth_iff (u:FullMap M X)
    {w lam K α D P R Q T A U:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal lam)(al:M.mem α lam)
    (whole:ZhuLevySlice Z w lam K lam P R)
    (low:ZhuLevySlice Z w lam K α Q T)
    (high:ZhuLevySlice Z w lam K D A U)
    (dr:∀ξ,M.mem ξ D↔M.mem ξ lam∧¬M.mem ξ α)
    {G:M.Domain→Prop}(g:Generic_d M P R P G)
    (hg:Generic_d M Q T Q (fun p=>M.mem p Q∧G p))
    (j:FullMap M (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)))
    (jg:∀a,Gval_d M Q T Q (fun p=>M.mem p Q∧G p) a (j.map a))
    {Jg:(extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)).Domain→Prop}
    (kg:Generic_d (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)) (j.map A) (j.map U) (j.map A) Jg)
    (tread:∀p,M.mem p A→(Jg (j.map p)↔G p))
    (k:FullMap (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)) X)
    (comm:∀a,k.map (j.map a)=u.map a)
    (i:FullMap (extension_l M Z P R P G) X)
    (ig:∀a y,Gval_d M P R P G a y→i.map y=u.map a)
    (r:FullMap (extension_l (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p))
      (preserves_zf_l (low.poset Z) Z hg) (j.map A) (j.map U) (j.map A) Jg) X)
    (rg:∀a y,Gval_d (extension_l M Z Q T Q (fun p=>M.mem p Q∧G p))
      (j.map A) (j.map U) (j.map A) Jg a y→r.map y=k.map a)
    {x:X.Domain}: ZhuSliceBirth Z u w lam K lam G x↔
      ZhuSliceBirth (preserves_zf_l (low.poset Z) Z hg) k (j.map w) (j.map lam) (j.map K) (j.map D) Jg x:=by
  let E:=extension_l M Z Q T Q (fun p=>M.mem p Q∧G p)
  let ZE:=preserves_zf_l (low.poset Z) Z hg
  have wh:E.IsOmega (j.map w):=image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZE) hw
  let hi:=zhu_levy_slice_image Z ZE j hw wh high
  have grow β (βl:M.mem β lam):
      ∃γ,M.mem γ lam∧M.MemberSubset β γ∧M.MemberSubset α γ:=by
    rcases ol.compare_eq_l Z.1 βl al with h|h|h
    · exact ⟨β,βl,fun _ h=>h,h.symm ▸ fun _ h=>h⟩
    · exact ⟨α,al,(ol.mem al).transitive.memberSubset h,fun _ h=>h⟩
    · exact ⟨β,βl,fun _ h=>h,(ol.mem βl).transitive.memberSubset h⟩
  have cut γ (γl:M.mem γ lam) (aγ:M.MemberSubset α γ):
      ∃C Pβ Rβ Aβ Uβ,
        (∀ξ,M.mem ξ C↔M.mem ξ D∧M.mem ξ γ)∧
        ZhuLevySlice Z w lam K γ Pβ Rβ ∧ ZhuLevySlice Z w lam K C Aβ Uβ ∧
        ∃ _gs:Generic_d M Pβ Rβ Pβ (fun p=>M.mem p Pβ∧G p),
        ∃ _ks:Generic_d E (j.map Aβ) (j.map Uβ) (j.map Aβ) (fun p=>E.mem p (j.map Aβ)∧Jg p),
        Miso_over_d (extension_l M Z Pβ Rβ Pβ (fun p=>M.mem p Pβ∧G p))
          (extension_l E ZE (j.map Aβ) (j.map Uβ) (j.map Aβ) (fun p=>E.mem p (j.map Aβ)∧Jg p))
          (Gval_d M Pβ Rβ Pβ (fun p=>M.mem p Pβ∧G p))
          (fun a=>Gval_d E (j.map Aβ) (j.map Uβ) (j.map Aβ) (fun p=>E.mem p (j.map Aβ)∧Jg p) (j.map a)):=by
    obtainₛ C,cr:=⟪ξ ∈ D | ξ∈γ⟫
    obtain ⟨Pβ,Rβ,sβ⟩:=zhu_levy_slice_exists Z (D:=γ) whole.positions
    obtain ⟨Aβ,Uβ,sr⟩:=zhu_levy_slice_exists Z (D:=C) whole.positions
    have sub:=ol.transitive.memberSubset γl
    have part ξ:M.mem ξ γ↔M.mem ξ α∨M.mem ξ C:=by
      constructor
      · intro h
        by_cases ha:M.mem ξ α
        · exact .inl ha
        · exact .inr ((cr ξ).mpr ⟨(dr ξ).mpr ⟨sub _ h,ha⟩,h⟩)
      · exact fun h=>h.elim (aγ _) (fun h=>((cr ξ).mp h).2)
    have dj ξ (a:M.mem ξ α):¬M.mem ξ C:=fun h=>((dr ξ).mp ((cr ξ).mp h).1).2 a
    have hc:M.MemberSubset C D:=fun ξ h=>((cr ξ).mp h).1
    obtain ⟨gs,ks,iso⟩:=zhu_prefix_stage_factor Z hw whole low high sβ sr sub part dj hc g hg j jg kg tread
    exact ⟨C,Pβ,Rβ,Aβ,Uβ,cr,sβ,sr,gs,ks,iso⟩
  have readImage {C γ:M.Domain}(cr:∀ξ,M.mem ξ C↔M.mem ξ D∧M.mem ξ γ):
      ∀ξ,E.mem ξ (j.map C)↔E.mem ξ (j.map D)∧E.mem ξ (j.map γ):=by
    intro ξ
    constructor
    · intro h
      obtain ⟨a,aC,rfl⟩:=(j.full C ξ).mp h
      exact ⟨j.mem.mpr ((cr a).mp aC).1,j.mem.mpr ((cr a).mp aC).2⟩
    · rintro ⟨hd,hγ⟩
      obtain ⟨a,ad,rfl⟩:=(j.full D ξ).mp hd
      exact j.mem.mpr ((cr a).mpr ⟨ad,j.mem.mp hγ⟩)
  have ueq:k.map (j.map w)=u.map w:=comm w
  constructor
  · rintro ⟨xr,β,B,Q0,T0,βl,br,bs,bg,bi,big,y,yx⟩
    obtain ⟨γ,γl,bγ,aγ⟩:=grow β βl
    obtain ⟨C,Pβ,Rβ,Aβ,Uβ,cr,sβ,sr,gs,ks,iso⟩:=cut γ γl aγ
    have sub:=ol.transitive.memberSubset γl
    have bb:M.MemberSubset B γ:=fun ξ h=>bγ _ ((br ξ).mp h).2
    obtain ⟨_,f,fg,v,vx⟩:=zhu_slice_birth_enlarge Z ZX u hw whole bs sβ bb sub g bg bi big i ig xr ⟨y,yx⟩
    let rs:=zhu_levy_slice_image Z ZE j hw wh sr
    have subr:E.MemberSubset (j.map C) (j.map D):=fun ξ h=>((readImage cr ξ).mp h).1
    obtain ⟨_,rr,_,rrg⟩:=zhu_levy_slice_stage ZE wh subr rs hi kg
    let rr':=rr.composed r
    have rrg' a y hy:rr'.map y=k.map a:=rg _ _ (rrg a y hy)
    obtain ⟨v',v'x⟩:=(zhu_prefix_birth_at Z ZE ZX j k u comm (sβ.poset Z) (rs.poset ZE) gs ks iso f fg rr' rrg' xr).mp ⟨v,vx⟩
    exact ⟨ueq.symm ▸ xr,j.map γ,j.map C,j.map Aβ,j.map Uβ,j.mem.mpr γl,readImage cr,rs,ks,rr',rrg',v',v'x⟩
  · rintro ⟨xr,β0,B,Q0,T0,βl,br,bs,bg,bi,big,y,yx⟩
    obtain ⟨β,βll,rfl⟩:=(j.full lam β0).mp βl
    obtain ⟨γ,γl,bγ,aγ⟩:=grow β βll
    obtain ⟨C,Pβ,Rβ,Aβ,Uβ,cr,sβ,sr,gs,ks,iso⟩:=cut γ γl aγ
    have sub:=ol.transitive.memberSubset γl
    let rs:=zhu_levy_slice_image Z ZE j hw wh sr
    have subr:E.MemberSubset (j.map C) (j.map D):=fun ξ h=>((readImage cr ξ).mp h).1
    have bγ':E.MemberSubset (j.map β) (j.map γ):=(image_subset_iff_l j.map j.inj j.full).mpr bγ
    have bb:E.MemberSubset B (j.map C):=fun ξ h=>(readImage cr ξ).mpr ⟨((br ξ).mp h).1,bγ' _ ((br ξ).mp h).2⟩
    obtain ⟨_,rr,rrg,v,vx⟩:=zhu_slice_birth_enlarge ZE ZX k wh hi bs rs bb subr kg bg bi big r rg xr ⟨y,yx⟩
    obtain ⟨_,f,_,fg⟩:=zhu_levy_slice_stage Z hw sub sβ whole g
    let f':=f.composed i
    have fg' a y hy:f'.map y=u.map a:=ig _ _ (fg a y hy)
    have xr':Fn0_d (u.map w) (u.map w) x:=ueq ▸ xr
    obtain ⟨v',v'x⟩:=(zhu_prefix_birth_at Z ZE ZX j k u comm (sβ.poset Z) (rs.poset ZE) gs ks iso f' fg' rr rrg xr').mpr ⟨v,vx⟩
    exact ⟨xr',γ,γ,Pβ,Rβ,γl,fun ξ=>⟨fun h=>⟨sub _ h,h⟩,fun h=>h.2⟩,sβ,gs,f',fg',v',v'x⟩
#print axioms zhu_prefix_birth_iff
end UltimateL.RouteCol
