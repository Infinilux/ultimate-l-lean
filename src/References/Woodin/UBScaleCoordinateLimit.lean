import UBScaleBundle
import UltimateL_WoodinScaleSameRealsLimit
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.JointFiber
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate DigitStage / digitStage_m (w A x k s) in M :=
  ⟪∀ i ∈ w, s ⊆ i → ∀ y, rd_entry0_sat_l(i,y,A) →
      ∀ a, rd_entry0_sat_l(k,a,x) → rd_entry0_sat_l(k,a,y)⟫

include C in
private theorem ordinal_cut {w s i : M.Domain} (hw : M.IsOmega w)
    (sw : M.mem s w) (iw : M.mem i w) (ni : ¬ M.mem i s) :
    M.MemberSubset s i := by
  rcases (hw.isOrdinal K).compare_eq_l Z.1 sw iw with h | h | h
  · exact h ▸ fun a ha => ha
  · exact ((hw.isOrdinal K).mem iw).transitive.memberSubset h
  · exact False.elim (ni h)

include C in
theorem digit_stages_prefix {w B A x : M.Domain} (hw : M.IsOmega w)
    (_fx : Fn0_d w w x) (_seq : Fn0_d w B A)
    (st : ∀ k, M.mem k w → ∃ s, M.mem s w ∧ DigitStage w A x k s) :
    ∀ n, M.mem n w → ∃ m, M.mem m w ∧ ∀ i, M.mem i w → ¬ M.mem i m →
      ∀ y, Rd_entry_d i y A → PrefixAgreement n w x y := by
  intro n nw
  let φ : BinarySchema 3 := ⟨closedₛ digitStage_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[x,A,w].get i,fun _=>w⟩
  have read k s : φ.denote ρ k s ↔ DigitStage w A x k s :=
    digitStage_sat_l Z.1 ((ρ.push k).push s) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨q,qf,qr⟩ := ZFC.uniformize_formula_l I C φ ρ (X:=n) (Y:=w)
    (fun k kn=>by
      obtain ⟨s,sw,p⟩ := st k ((hw.isOrdinal K).transitive n nw k kn)
      exact ⟨s,sw,(read k s).mpr p⟩)
  obtain ⟨m,mw,qm⟩ := ec_finite_bound_l Z hw nw (fn0_of_function_l K qf)
  refine ⟨m,mw,fun i iw ni y iy k kn a aw ka=>?_⟩
  obtain ⟨s,sm,ks⟩ := qm.2.1 k kn
  have si := ((hw.isOrdinal K).mem mw).transitive.memberSubset sm
  exact (read k s).mp (qr k s ks) i iw (fun z zs=>ordinal_cut C hw mw iw ni z (si z zs)) y iy a ka

include C in
theorem actual_bundled_scale_coordinate_limit {w Λ Y F T B D η G S V : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (proj : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T x ↔ M.mem x B))
    (realB : ∀ y, M.mem y B → Fn0_d w w y)
    (gread : ∀ u a, Rd_entry_d u a G ↔ M.mem u D ∧ IndexedNorm Z w Λ Y F T u a)
    (bundle : ∀ x g, Rd_entry_d x g V → BundleValue G x g)
    (_space : M.IsFunctionSpace I S w η) (_vf : M.IsSetFunctionFromTo I V B S) :
    ScaleCoordinateLimit w η B V := by
  have rank_from_vector n y a g (yg : Rd_entry_d y g V) (na : Rd_entry_d n a g) :
      NormValue Z w Λ Y F T n y a := by
    obtain ⟨q,qp,qa⟩ := (bundle y g yg n a).mp na
    obtain ⟨_,i,x,ip,nv⟩ := (gread q a).mp qa
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp ip
    exact nv
  intro x A fx seq cv
  have stage k (kw : M.mem k w) : ∃ s, M.mem s w ∧ DigitStage w A x k s := by
    obtain ⟨z,b,m,kz,bη,mw,stable⟩ := cv k kw
    exact ⟨m,mw,fun i iw mi y iy a ka=>by
      obtain ⟨g,yg,zy,bg⟩ := stable i iw mi y iy
      have eq := (fn0_function_l K fx).1.2 k z a kz ka
      exact eq ▸ zy⟩
  have conv := digit_stages_prefix C hw fx seq stage
  have stable : ∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ j, M.mem j w → ¬ M.mem j m →
        ∀ y z a b, Rd_entry_d i y A → Rd_entry_d j z A →
          NormValue Z w Λ Y F T n y a → NormValue Z w Λ Y F T n z b → a=b := by
    intro n nw
    obtain ⟨d,c,m,nd,cη,mw,st⟩ := cv n nw
    refine ⟨m,mw,fun i iw ni j jw nj y z a b iy jz na nb=>?_⟩
    obtain ⟨g,yg,yd,gc⟩ := st i iw (ordinal_cut C hw mw iw ni) y iy
    obtain ⟨h,zh,zd,hc⟩ := st j jw (ordinal_cut C hw mw jw nj) z jz
    have eqA := norm_value_unique Z hw oΛ pair na (rank_from_vector n y c g yg gc)
    have eqB := norm_value_unique Z hw oΛ pair nb (rank_from_vector n z c h zh hc)
    exact eqA.trans eqB.symm
  exact (actual_ordinary_scale_limit Z hw oΛ pair fs proj realB seq fx conv stable).1
#print axioms digit_stages_prefix
#print axioms actual_bundled_scale_coordinate_limit
end UltimateL.HODSeat.UBScaleSource
