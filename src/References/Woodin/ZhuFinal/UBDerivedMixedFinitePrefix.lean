import UBDerivedGroundMixedParams
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
universe u
variable {M:Structure.{u}} (hZF:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
set_option maxHeartbeats 7000000
theorem vp_mixed_sequence_prefix_l {ω A P R W r : M.Domain}
    (name : Rp_name_d hZF ω A P r) (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d hZF ω A P R)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (j : M.Domain → (extension_l M hZF P R P G).Domain) (ground : ∀ a, Gval_d M P R P G a (j a))
    {Z B k s : (extension_l M hZF P R P G).Domain} (value : Qval_d M P R P G r Z)
    (a : M.Domain) (mix : ∀ x, (extension_l M hZF P R P G).mem x B ↔ (extension_l M hZF P R P G).mem x Z ∨ x=j a)
    (nonempty:∃ x,(extension_l M hZF P R P G).mem x Z)
    (hk : k ∈ j ω) (seq : Fn0_d k B s) :
    ∃ n C S b τ, M.mem n ω ∧ Fp_stage_d hZF ω A n C S b ∧ Name_d M C τ ∧ Qval_d M P R P G τ s := by
  let E := extension_l M hZF P R P G
  have O := product.order_l hZF
  have hE : E.Models ZF := preserves_zf_l O hZF generic
  obtain_dep ⟨p,hp⟩ := generic.inhabited
  obtain_dep ⟨j₀,checks,jf,ji⟩ := check_map_l O hZF generic hp
  have same : j₀ = j := funext fun a => (gval_check_map_l O hZF generic hp j₀ checks a (j a)).mp (ground a)
  subst j₀
  have omega : E.IsOmega (j ω) := image_omega_l (hEN := hE.1) j ji jf hZF
    (internal_foundation_l O hZF generic) hw (fun T => KP.difference_exists_d (ZF.modelsKP hE) T (j ω))
  obtain_dep ⟨V,F,fn,stages,union,mono⟩ := name.stages_l hZF hw fa product generic j ground value
  obtain ⟨r0,r0Z⟩ := nonempty
  let IE := kp_pair_l (ZF.modelsKP hE)
  obtainₛ (point) t,tf,read := ⟪i∈k ↦ y∈Z |
    (entry_sat_l(i,y,s)∧y∈Z)∨((∃ v,entry_sat_l(i,v,s)∧v∉Z)∧y=r0)⟫ using IE
  case value =>
    intro i ik
    obtain ⟨v,vB,iv⟩ := seq.2.1 i ik
    have sf := fn0_function_l (ZF.modelsKP hE) seq
    by_cases vZ:E.mem v Z
    · exact ⟨v,vZ,.inl ⟨iv,vZ⟩,fun y h=>h.elim (fun h=>sf.1.2 _ _ _ iv h.1)
        (fun h=>by obtain ⟨u,iu,uz⟩:=h.1; exact (uz (sf.1.2 _ _ _ iv iu ▸ vZ)).elim)⟩
    · exact ⟨r0,r0Z,.inr ⟨⟨v,iv,vZ⟩,rfl⟩,fun y h=>h.elim
        (fun h=>(vZ (sf.1.2 _ _ _ h.1 iv ▸ h.2)).elim) (fun h=>h.2.symm)⟩
  obtain_dep ⟨ind,hi,Y,ay,cover⟩ := increasing_finite_cover_l hE omega fn (fun x hx => (union x).mp hx) mono hk
    (fn0_of_function_l (ZF.modelsKP hE) tf)
  obtain ⟨n,hn,rfl⟩ := (jf ω ind).mp hi
  obtain_dep ⟨_,u,⟨C,S,b,stage,D₀,t,W₀,data⟩,vu⟩ := (stages n Y).mp ay
  let H : M.Domain → Prop := fun p => M.mem p C ∧ G p
  let D := extension_l M hZF C S C H
  obtain_dep ⟨small,e,ei,ef,keep,base⟩ := stage.stage.extension_l hZF product hw hn fa generic
  have hD : D.Models ZF := preserves_zf_l (stage.stage.order_l hZF) hZF small
  obtain_dep ⟨q,hq⟩ := small.inhabited
  have hb := small.upward q b hq stage.member (stage.top q (small.proper q hq).1)
  obtain_dep ⟨l,groundL,B,vB,_⟩ := data.value_l hZF (stage.stage.order_l hZF) small hb
  have eB : e B = Y := qval_unique_l (keep B u vB) vu
  have commute a : e (l a) = j a := (base a (l a) (groundL a)).unique_l O hZF generic (ground a)
  obtain_dep ⟨l₀,checkL,lf,li⟩ := check_map_l (stage.stage.order_l hZF) hZF small hq
  have same : l₀ = l := funext fun a => (gval_check_map_l (stage.stage.order_l hZF) hZF small hq l₀ checkL a (l a)).mp (groundL a)
  subst l₀
  have omegaD : D.IsOmega (l ω) := image_omega_l (hEN := hD.1) l li lf hZF
    (internal_foundation_l (stage.stage.order_l hZF) hZF small) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP hD) T (l ω))
  have fs := fn0_function_l (ZF.modelsKP hE) seq
  obtain ⟨B',br⟩ := KP.exists_insert (ZF.modelsKP hD) B (l a)
  have bounded : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hE)) s k (e B') := by
    refine ⟨fs.1,fs.2.1,fun i hi => ?_⟩
    obtain_dep ⟨x,xB,ix⟩ := seq.2.1 i hi
    have mem : E.mem x (e B) ∨ x=e (l a) := by
      rcases (mix x).mp xB with xZ|eq
      · exact .inl (eB.symm ▸ cover i x hi ((read i x).mpr ⟨hi,.inl ⟨ix,xZ⟩⟩))
      · exact .inr (eq.trans (commute a).symm)
    exact ⟨x,mem.elim
      (fun h=>by obtain ⟨u,uB,eq⟩:=(ef B x).mp h; exact (ef B' x).mpr ⟨u,(br u).mpr (.inl uB),eq⟩)
      (fun eq=>(ef B' x).mpr ⟨l a,(br _).mpr (.inr rfl),eq.symm⟩),ix⟩
  obtain_dep ⟨_,s₀,_,_,_,eq⟩ := image_finite_function_pull_l hD hE e ei ef omegaD
    (by simpa only [commute] using omega) (by simpa only [commute] using hk) bounded
  obtain_dep ⟨τ,nt,vt⟩ := value_name_l s₀
  exact_pack ⟨n,C,S,b,τ,hn,stage,nt,eq ▸ keep s₀ τ vt⟩

#print axioms vp_mixed_sequence_prefix_l
end UltimateL.HODSeat.RelativeDegree.Vopenka
