import UBStrongCodeCountedRange
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

set_predicate VpSeen / vpSeen_m (p π q) in M :=
  ⟪∃ f,VpRange(p,f) ∧ rd_entry0_sat_l(f,q,π)⟫

set_predicate VpConfigExtend / vpConfigExtend_m (p p' s π σ H) in M :=
  ⟪(∀ f,VpRange(p,f) → VpRange(p',f)) ∧ VpRange(p',s) ∧
    (∀ h ∈ H,∀ q,rd_entry0_sat_l(h,q,σ) → (∀ t,VpRange(h,t) → VpSeen(p,π,t)) →
      VpSeen(p',π,q))⟫

include Z in
theorem vp_countable_enum {w A : M.Domain}
    (ct : M.CardinalLessOrEqual J A w) (ne : ∃ x,M.mem x A) :
    ∃ e,M.IsSetFunctionFromTo J e w A ∧ M.IsSetSurjectiveOnto J e w A := by
  obtain ⟨g,gi⟩ := ct
  obtain ⟨a,aa⟩ := ne
  obtain ⟨e,ef,ret⟩ := ZF.injection_retract_l J Z gi (fun x hx=>hx) aa
  refine ⟨e,ef,fun x xa=>?_⟩
  obtain ⟨i,iw,xi⟩ := gi.1.2.2 x xa
  exact ⟨i,iw,ret x i xi⟩

/-- An actual next configuration extends the set of representatives
and contains a representative of every strategy output on any finite
history in the old quotient range. Only set DC on omega is used. -/
theorem vp_config_extend {w X Q p π σ H s : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (pf : M.IsSetFunctionFromTo J p w X)
    (πf : M.IsSetFunctionFromTo J π X Q) (πonto : M.IsSetSurjectiveOnto J π X Q)
    (Hf : Fseq_space_d J w Q H) (σf : M.IsSetFunctionFromTo J σ H Q)
    (sx : M.mem s X) :
    ∃ p',M.IsSetFunctionFromTo J p' w X ∧ VpConfigExtend p p' s π σ H := by
  obtain ⟨g,gf,gr⟩ := ZF.fseq_compose_l J Z πf pf
  obtain ⟨L,Lct,Llaw,Lsub⟩ := vp_counted_range Z hw gf
  have seen q : M.mem q L ↔ VpSeen p π q := by
    refine (Llaw q).trans ⟨?_,?_⟩
    · rintro ⟨n,nq⟩
      obtain ⟨f,nf,fq⟩ := (gr.2 n q).mp nq
      exact ⟨f,⟨n,nf⟩,fq⟩
    · rintro ⟨f,⟨n,nf⟩,fq⟩
      exact ⟨n,(gr.2 n q).mpr ⟨f,nf,fq⟩⟩
  obtain ⟨T,Tf,Tct⟩ := ZF.fseq_countable_space_l J Z hw Lct
  have tne : ∃ t,M.mem t T := by
    obtain ⟨o,empty,ow⟩ := hw.1.1
    have ofn : M.IsSetFunctionFromTo J o o L := by
      refine ⟨⟨fun z zo=>(empty z zo).elim,fun i a b ia _=>?_⟩,
        fun i=>⟨fun io=>(empty i io).elim,fun ⟨a,z,_,zo⟩=>(empty z zo).elim⟩,
        fun i io=>(empty i io).elim⟩
      obtain ⟨z,_,zo⟩ := ia
      exact (empty z zo).elim
    exact ⟨o,(Tf o).mpr ⟨o,ow,ofn⟩⟩
  obtain ⟨e,ef,eo⟩ := vp_countable_enum Z Tct tne
  obtainₛ B,bu := ⟪w ∪ X⟫
  obtainₛ C,_rel,Cr := ⟪n,f ∈ B | ∃ h q,rd_entry0_sat_l(n,h,e) ∧
    rd_entry0_sat_l(h,q,σ) ∧ rd_entry0_sat_l(f,q,π)⟫ using J
  have total n (nw : M.mem n w) : ∃ f,M.mem f X ∧ Rd_entry_d n f C := by
    obtain ⟨h,ht,nh⟩ := ef.2.2 n nw
    obtain ⟨q,qq,hq⟩ := σf.2.2 h ((vp_subword Z Lsub Hf Tf).mp ht).1
    obtain ⟨f,fx,fq⟩ := πonto q qq
    exact ⟨f,fx,(Cr n f).mpr ⟨(bu n).mpr (.inl nw),(bu f).mpr (.inr fx),h,q,nh,hq,fq⟩⟩
  obtain ⟨v,vf,pick⟩ := dc_uniformize_l Z hw dc total
  have vf' := fn0_function_l K vf
  obtain ⟨L₀,L₀ct,L₀law,L₀sub⟩ := vp_counted_range Z hw pf
  obtain ⟨L₁,L₁ct,L₁law,L₁sub⟩ := vp_counted_range Z hw vf'
  obtain ⟨L₂,L₂law⟩ := KP.exists_unionOfTwo K L₀ L₁
  have L₂ct := ZF.countable_union_two_l J Z hw L₀ct L₁ct L₂law
  obtain ⟨L₃,L₃law⟩ := KP.exists_insert K L₂ s
  have L₃ct := ZF.countable_insert_l J Z hw L₂ct L₃law
  obtain ⟨p',p'f,p'o⟩ := vp_countable_enum Z L₃ct ⟨s,(L₃law s).mpr (.inr rfl)⟩
  have p'f' : M.IsSetFunctionFromTo J p' w X := ⟨p'f.1,p'f.2.1,fun n nw=>by
    obtain ⟨f,fl,nf⟩ := p'f.2.2 n nw
    have fx : M.mem f X := ((L₃law f).mp fl).elim
      (fun h=>((L₂law f).mp h).elim (L₀sub f) (L₁sub f)) (fun eq=>eq.symm ▸ sx)
    exact ⟨f,fx,nf⟩⟩
  have reach f (fl : M.mem f L₃) : VpRange p' f := by
    obtain ⟨n,_,nf⟩ := p'o f fl
    exact ⟨n,nf⟩
  refine ⟨p',p'f',?_,reach s ((L₃law s).mpr (.inr rfl)),?_⟩
  · intro f ff
    exact reach f ((L₃law f).mpr (.inl ((L₂law f).mpr (.inl ((L₀law f).mpr ff)))))
  · intro h hH q hq ht
    have hT := (vp_subword Z Lsub Hf Tf).mpr ⟨hH,fun t tr=>(seen t).mpr (ht t tr)⟩
    obtain ⟨n,nw,nh⟩ := eo h hT
    obtain ⟨f,fx,nf⟩ := vf'.2.2 n nw
    obtain ⟨_,_,h',q',nh',hq',fq'⟩ := (Cr n f).mp (pick n f nf)
    have eqh := ef.1.2 n h' h nh' nh
    subst h'
    have eqq := σf.1.2 h q' q hq' hq
    subst q'
    exact ⟨f,reach f ((L₃law f).mpr (.inl ((L₂law f).mpr (.inr ((L₁law f).mpr ⟨n,nf⟩))))),fq'⟩

#print axioms vp_config_extend
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
