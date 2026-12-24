import UBScaleDigitSeed
import UBScaleConverseBranch
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CZ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CZ
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 1800000 in
/-- Actual generic completion of the same signed tree in an ambient
ZFC model. The only remaining source inputs are true generic
one-step witnesses, accepted root and digit witnesses with monotonicity.
All hull, registration and complete branch data are constructed. -/
theorem generic_branch_complete_l {ω X Q V C H L Tgood Dgood Kgood
    Ys Yg Zg Fs As Fg Ag ds dg hg lg rg Zg₀ W Y a b c d l r F A
    de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An a₀ Aa x β τ p : M.Domain}
    {φ : Formula 1 7} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω X L) (opD : M.IsCartesianProduct I Dgood Tgood L)
    (opK : M.IsSetFunctionFromTo I Kgood Dgood X) (opCount : M.CardinalLessOrEqual I Tgood ω)
    (gn : Gn_tree_d Z ω X Q V Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω X Q C Ys Yg Zg Fs As Fg Ag ds dg hg lg Zg₀ W Y a b c d l r F A)
    (link : Nr_link_d Z joint V de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (signed : S3_tree_d Z φ link.tree a₀ Aa) (params : Jt_params_d ω X Q V C)
    (buildSh : ∀ {N e : M.Domain}, M.MemberSubset N X → Fc_closed_d I ω Tgood Kgood N →
      Fn0_d ω N e → M.IsSetSurjectiveOnto I e ω N →
      ∃ q, M.IsSetFunctionFromTo I q ω Ys ∧ Branch_d Fs As q ∧ Fseq_recode_d I ds q e)
    (βX : M.mem β X) (τX : M.mem τ X) (pX : M.mem p X) (pH : M.mem p H)
    (proper : ∀ p, M.mem p H → M.mem p Q)
    (step : ∀ p a, M.mem p X → M.mem a X → M.mem p H → ∃ q, M.mem q X ∧ Gh_step_d Q V H p a q)
    (fx : Fn0_d ω ω x)
    (base : M.mem β Q ∧ Rd_entry_d p β V ∧ Nr_base_d X Q V ω β τ p)
    (root : S3_check_d φ X Q V ω a₀ β τ p)
    (digit : ∀ i, M.mem i ω → ∃ q y, M.mem q X ∧ M.mem q H ∧ Rd_entry_d i y x ∧ Nr_edge_d X Q V β τ i y q)
    (strengthen : ∀ i y q r, M.mem i ω → M.mem y ω → M.mem q H → M.mem r H →
      Rd_entry_d r q V → Nr_edge_d X Q V β τ i y q → Nr_edge_d X Q V β τ i y r) :
    ∃ q, M.IsSetFunctionFromTo I q ω Yn ∧ Branch_d Fn Aa q ∧ Fseq_recode_d I dx q x := by
  obtain ⟨U,subU,countU,chosen⟩ := digit_seed_l CZ hw digit
  have fC := fn0_function_l (ZF.modelsKP Z) params.function
  obtain ⟨C₀,range⟩ := ZF.exists_range_of_setFunction Z I fC.1 fC.2.1
  have ontoC : M.IsSetSurjectiveOnto I C ω C₀ := fun q hq=>(range q).mp hq |>.elim
    (fun i iq=>⟨i,fC.input_mem_of_pairMember iq,iq⟩)
  have fC₀ := fn0_function_l (ZF.modelsKP Z) (params.function.retarget_l (fun i q iq=>(range q).mpr ⟨i,iq⟩))
  obtain ⟨ι,inj⟩ := ZFC.surjection_bound_l I CZ fC₀ ontoC
  have subC q (hq : M.mem q C₀) : M.mem q X := (range q).mp hq |>.elim (fun i iq=>fC.output_mem_of_pairMember iq)
  obtain ⟨D₀,fin,fd⟩ := ZF.finite_params_l I Z hw (fun i : Fin 3 => [p,β,τ].get i)
  have owns : ∀ i : Fin 3, M.mem ([p,β,τ].get i) X :=
    Fin.cases pX (Fin.cases βX (Fin.cases τX (fun i=>i.elim0)))
  have subD q (hq : M.mem q D₀) : M.mem q X := (fd q).mp hq |>.elim (fun i eq=>eq ▸ owns i)
  obtain ⟨B₀,u₀⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) U C₀
  obtain ⟨B,u₁⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) B₀ D₀
  have countB := ZF.countable_union_two_l I Z hw (ZF.countable_union_two_l I Z hw countU ⟨ι,inj⟩ u₀)
    (ZF.finite_countable_l I Z hw fin) u₁
  have subB q (hq : M.mem q B) : M.mem q X := ((u₁ q).mp hq).elim
    (fun h=>((u₀ q).mp h).elim (subU q) (subC q)) (subD q)
  have pB : M.mem p B := (u₁ p).mpr (.inr ((fd p).mpr ⟨0,rfl⟩))
  obtain ⟨N,e,f,ug,vg,inside,sub,count,closed,fe,onto,fN,ff,fu,fv,gnRun,reg,kept,zero,cofinal⟩ :=
    generic_closed_run_l CZ hw space opD opK opCount subB countB pB pH proper step
  have bN := inside β ((u₁ β).mpr (.inr ((fd β).mpr ⟨1,rfl⟩)))
  have tN := inside τ ((u₁ τ).mpr (.inr ((fd τ).mpr ⟨2,rfl⟩)))
  have cN i q (iq : Rd_entry_d i q C) : M.mem q N :=
    inside q ((u₁ q).mpr (.inl ((u₀ q).mpr (.inr ((range q).mpr ⟨i,iq⟩)))))
  obtain ⟨s,fs,bs,se⟩ := buildSh sub closed fe onto
  have total i (hi : M.mem i ω) : ∃ k, M.mem k ω ∧ Nr_hit_d X Q V β τ x f i k := by
    obtain ⟨q,y,qU,qH,iy,row⟩ := chosen i hi
    have qN := inside q ((u₁ q).mpr (.inl ((u₀ q).mpr (.inl qU))))
    obtain ⟨k,r,kr,rq⟩ := cofinal q qN qH
    exact ⟨k,(ff.bound_l kr).1,y,r,iy,kr,strengthen i y q r hi (fx.bound_l iy).2 qH (kept k r kr) rq row⟩
  exact signed_branch_from_run_l Z hw gn joint link signed params sub cN fe onto ff fu fv reg gnRun fs bs se
    fx bN tN base root zero total

#print axioms generic_branch_complete_l
end UltimateL.HODSeat.UBScaleSource
