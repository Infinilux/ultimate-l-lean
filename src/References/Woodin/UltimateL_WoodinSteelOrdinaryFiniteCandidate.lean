import UltimateL_WoodinSteelTaggedNodeConcentration
import UltimateL_WoodinSteelMixedSeedCandidate

/-! Exact finite candidate on the original κ-cut for each old bounded
ordinary node, constructed from the same ground seed family. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem zip_target {n D₀ R P Q s v b : M.Domain}
    (cart : M.IsCartesianProduct I Q R P) (fs : Fn0_d n R s) (fv : Fn0_d n P v)
    (fb : Fn0_d n D₀ b) (zz : Td_zip_d s v b) : Fn0_d n Q b := by
  obtain ⟨b',fb',zz'⟩ := td_zip_exists_l Z cart fs fv
  have eq := (fn0_function_l (ZF.modelsKP Z) fb).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) fb').1.1 (fun i p => (zz i p).trans (zz' i p).symm)
  exact eq.symm ▸ fb'

include Z in
theorem steel_ordinary_finite_candidate {w δ κ L X R A V Y S B i κ' H Q QH Qκ T Tκ ℓ s a b D F pool A₀ : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (rL : V_d I L V) (limL : M.IsLimitOrdinal L) (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (tags : ∀ r p, M.mem r V → KPair_d M r w p →
      (M.mem r B ↔ ColumnNode (M:=M) w δ Q T p))
    (wH : M.mem w H) (HL : M.mem H L) (Lδ : M.mem L δ) (κL : M.mem κ L)
    (upper : M.IsCartesianProduct I Q w δ) (lower : M.IsCartesianProduct I QH w H)
    (small : M.IsCartesianProduct I Qκ w κ)
    (words : Fseq_space_d I w Q A₀) (tree : Tree_d A₀ T)
    (cut : ∀ m t, M.mem m w → Fn0_d m Qκ t → (M.mem t Tκ ↔ M.mem t T))
    (space : Fseq_space_d I w H D) (family : Es_family_d I i κ H D F)
    (good : CompletePool (M:=M) w κ pool)
    (ℓw : M.mem ℓ w) (fs : Fn0_d ℓ w s) (fa : Fn0_d ℓ H a) (fb : Fn0_d ℓ QH b)
    (bt : M.mem b T) (zz : Td_zip_d s a b) :
    ∃ t, Fn0_d ℓ pool t ∧ Rq_candidate_d w κ Qκ Tκ s t ∧
      (∀ n u, Rd_entry_d n u t ↔ M.mem n ℓ ∧ ∃ d, Fn0_d n H d ∧ M.MemberSubset d a ∧ Rd_entry_d d u F) ∧
      (∀ n u, Rd_entry_d n u t → ∀ A', M.mem A' u → ∀ z, M.mem z A' → Fn0_d n κ z) := by
  let K := ZF.modelsKP Z
  let hZF := Z
  have ow := hw.isOrdinal K
  have Hδ := lim.1.transitive.memberSubset (lim.1.transitive L Lδ H HL)
  have Hk : M.MemberSubset H κ' := fun v vh => strong.above v (limL.1.transitive H HL v vh)
  obtainₛ G,allF := ⟪w ⟶ H⟫ using I
  have hV := ZF.v_ordinal_mem_l I Z rL HL
  have wV := ZF.v_ordinal_mem_l I Z rL (limL.1.transitive H HL w wH)
  have dV := ZF.v_fseq_mem_l I Z rL limL hw wV hV space
  have gV := ZF.v_function_space_mem_l I Z rL limL hV ((limL.1.mem HL).transitive.memberSubset wH) allF
  have sub : M.MemberSubset D Y := fun v vd => strong.cover v (v_transitive_l I rL D dV v vd)
  obtain ⟨U,ran⟩ := ZF.exists_range_of_setFunction Z I family.1 family.2.1
  have typed {n d u} (fd : Fn0_d n H d) (du : Rd_entry_d d u F) :
      ∃ X₀, Rq_words_d n κ X₀ ∧ FilterZF.Maximal_d (ℳ:=M) X₀ u ∧ Ed_complete_d κ X₀ u := by
    obtain ⟨m,X₀,fm,ws,_,ul,cp⟩ := es_family_ultra_l I Z hw rank lim strong.embedding strong.transitive
      strong.critical Hk space sub family du
    have mn := fm.domain_eq_l Z.1 fd
    exact mn ▸ ⟨X₀,ws,ul,cp⟩
  have inside : M.MemberSubset U pool := by
    intro u uU
    obtain ⟨d,du⟩ := (ran u).mp uU
    obtain ⟨n,nw,fn⟩ := (space d).mp ((family.2.2 d u).mp du).1
    obtain ⟨X₀,ws,ul,cp⟩ := typed (fn0_of_function_l K fn) du
    exact (good u).mpr ⟨n,X₀,nw,ws,ul,cp⟩
  let af := fn0_function_l K fa
  let sf := fn0_function_l K fs
  let bf := fn0_function_l K fb
  obtain ⟨h,hf,acut,_⟩ := ds_extend_l I Z hw ℓw af wH
  obtain ⟨t₀,tF,read,coh,_⟩ := tower_along_branch Z hw rank lim strong.embedding strong.transitive
    strong.critical Hk space sub allF (strong.cover _ gV) family ran (fn0_of_function_l K hf)
  obtain ⟨t,tc⟩ := ZF.exists_restriction Z I t₀ ℓ
  have tf := tc.isSetFunctionFromTo (fn0_function_l K (tF.mono_target_l inside)) (ow.transitive.memberSubset ℓw)
  have rows n u : Rd_entry_d n u t ↔ M.mem n ℓ ∧ ∃ d, Fn0_d n H d ∧ M.MemberSubset d a ∧ Rd_entry_d d u F := by
    refine (tc.2 n u).trans ⟨?_,?_⟩
    · rintro ⟨nl,nu⟩
      obtain ⟨_,d,fd,dh,du⟩ := (read n u).mp nu
      let df := fn0_function_l K fd
      exact ⟨nl,d,fd,ds_prefix_mono_l I df af.1 ((ds_restrict_iff_l I df hf.1).mpr dh) acut
        ((ow.mem ℓw).transitive.memberSubset nl),du⟩
    · rintro ⟨nl,d,fd,da,du⟩
      have ah := (ds_restrict_iff_l I af hf.1).mp acut
      exact ⟨nl,(read n u).mpr ⟨ow.transitive ℓ ℓw n nl,d,fd,fun t ht => ah t (da t ht),du⟩⟩
  refine ⟨t,fn0_of_function_l K tf,⟨?_,fun n m u v nu mv =>
    coh n m u v ((tc.2 n u).mp nu).2 ((tc.2 m v).mp mv).2⟩,rows,?_⟩
  · intro n u nu
    obtain ⟨nl,d,fd,da,du⟩ := (rows n u).mp nu
    have nw := ow.transitive ℓ ℓw n nl
    have nℓ := (ow.mem ℓw).transitive.memberSubset nl
    obtain ⟨s',sc⟩ := ZF.exists_restriction Z I s n
    obtain ⟨b',bc⟩ := ZF.exists_restriction Z I b n
    let sf' := sc.isSetFunctionFromTo sf nℓ
    let bf' := bc.isSetFunctionFromTo bf nℓ
    have ss := (ds_restrict_iff_l I sf' sf.1).mp sc
    have zz' := zz.restrict_l Z sc ((ds_restrict_iff_l I (fn0_function_l K fd) af.1).mpr da) bc
    have fb' := fn0_of_function_l K bf'
    have full := zip_target Z upper (fn0_of_function_l K sf') (fd.mono_target_l Hδ) fb' zz'
    have b't := tree.2 b bt b' ((words b').mpr ⟨n,nw,fn0_function_l K full⟩)
      ((ds_restrict_iff_l I bf' bf.1).mp bc)
    obtain ⟨X₀,E,xx,eu,sec⟩ := steel_ordinary_node_concentrates Z hw rank lim rL limL strong tags wH HL
      Lδ κL upper lower small cut space sub family nw (fn0_of_function_l K sf') fd du ⟨b',b't,fb',zz'⟩
    exact ⟨E,u,X₀,s',nu,eu,xx,fn0_of_function_l K sf',ss,sec⟩
  · intro n u nu A' au z za
    obtain ⟨_,d,fd,_,du⟩ := (rows n u).mp nu
    obtain ⟨X₀,ws,ul,_⟩ := typed fd du
    exact (ws z).mp (ul.1.1 A' au z za)

#print axioms steel_ordinary_finite_candidate
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
