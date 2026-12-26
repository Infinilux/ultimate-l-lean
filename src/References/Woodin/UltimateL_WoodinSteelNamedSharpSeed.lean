import UltimateL_WoodinSteelNamedSharpTarski
/-! Actual generators of the elementary hull for an arbitrary set C of
reals. No wellorder of the reals, extra ordinal parameters, or additional
parameter coding C by a real is used. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
private theorem pair_closed {P : M.Domain → Prop} (dcl : UniqueClosed P) {a b p : M.Domain}
    (pa : P a) (pb : P b) (h : Pair_d M p a b) : P p := by
  let φ : UnarySchema 2 := ⟨closedₛ pair0_m .newest (.bound 1) (.bound 2)⟩
  let σ : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  exact dcl φ σ p (Fin.cases pa (fun _ => pb)) (fun y => (UnarySchema.read_open _ _ σ y).trans
    ((pair0_sat_l Z.1 (σ.push y) .newest (.bound 1) (.bound 2)).trans
      ⟨fun hy => Z.1.eq_of_same_members y p (fun t => (hy t).trans (h t).symm),fun eq => eq.symm ▸ h⟩))

set_option maxHeartbeats 1600000 in
theorem named_generators_contain_seed {w R C S : M.Domain} (real : Baire_d I w R)
    (standard : Omega_std_d w) (cr : M.MemberSubset C R) (base : Seed (M:=M) C R S)
    {P : M.Domain → Prop} (dcl : UniqueClosed P) (pc : P C)
    (reals : ∀ r, M.mem r R → P r) : P S ∧ ∀ u, M.mem u S → P u := by
  let ψw : UnarySchema 0 := ⟨closedₛ Formula.isOmega .newest⟩
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => w⟩
  have pw := dcl ψw σ w (fun i => Fin.elim0 i) (fun y => (UnarySchema.read_open _ _ σ y).trans
    ((Formula.satisfies_isOmega_iff (σ.push y) .newest).trans ⟨fun h => h.eq_l Z.1 real.1,fun eq => eq.symm ▸ real.1⟩))
  let φR : UnarySchema 1 := ⟨closedₛ Formula.isFunctionSpace kpair_convention_l .newest (.bound 1) (.bound 1)⟩
  let η : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have pr := dcl φR η R (fun _ => pw) (fun y => (UnarySchema.read_open _ _ η y).trans
    ((Formula.satisfies_isFunctionSpace_iff I Z.1 (η.push y) .newest (.bound 1) (.bound 1)).trans
      ⟨fun h => Z.1.eq_of_same_members y R (fun x => (h x).trans (real.2 x).symm),fun eq => eq.symm ▸ real.2⟩))
  have nat (x : M.Domain) (xw : M.mem x w) : P x := by
    obtain ⟨n,hn⟩ := standard _ xw
    let φ : UnarySchema 0 := ⟨closedₛ[num0_closed_l n .newest rfl] num0_m n .newest⟩
    exact dcl φ σ x (fun i => Fin.elim0 i) (fun y => (UnarySchema.read_open _ _ σ y).trans
      ((num0_sat_l Z.1 n (σ.push y) .newest).trans ⟨fun hy => num_unique_l Z.1 hy hn,fun eq => eq.symm ▸ hn⟩))
  obtain ⟨U,tc⟩ := ZF.tc_exists_l I Z R
  have fn r (hr : M.mem r R) := fn0_of_function_l K ((real.2 r).mp hr)
  have pu x (xu : M.mem x U) : P x := by
    have reach := (tc_real_reach_l Z real.1 fn tc x).mp xu
    simp only [tc_real_reach_d] at reach
    rcases reach with rfl|⟨r,hr,rfl | ⟨t,ht,rfl | ⟨v,hv,rfl | ⟨i,hi,rfl⟩⟩⟩⟩
    · exact pr
    · exact reals _ hr
    · obtain ⟨i,iw,j,jw,ij⟩ := (fn r hr).1 x ht
      let φ : UnarySchema 2 := ⟨closedₛ kpair0_m .newest (.bound 1) (.bound 2)⟩
      let ν : Env M 2 := ⟨Fin.cases i (fun _ => j),fun _ => x⟩
      exact dcl φ ν x (Fin.cases (nat i iw) (fun _ => nat j jw)) (fun y => (UnarySchema.read_open _ _ ν y).trans
        ((kpair0_sat_l Z.1 (ν.push y) .newest (.bound 1) (.bound 2)).trans
          ⟨fun hy => kpair_unique_l M Z.1 hy ij,fun eq => eq.symm ▸ ij⟩))
    · obtain ⟨i,iw,j,jw,a,b,ha,hb,ab⟩ := (fn r hr).1 t ht
      rcases (ab x).mp hv with rfl|rfl
      · exact pair_closed Z dcl (nat i iw) (nat i iw) (fun y => (ha y).trans ⟨Or.inl,fun h => h.elim id id⟩)
      · exact pair_closed Z dcl (nat i iw) (nat j jw) hb
    · obtain ⟨i,iw,j,jw,ij⟩ := (fn r hr).1 t ht
      exact ((kpair_union_l M ij x).mp ⟨v,hv,hi⟩).elim (fun eq => nat x (eq.symm ▸ iw)) (fun eq => nat x (eq.symm ▸ jw))
  obtain ⟨p,pair,_,_,_,cover,_⟩ := gh_seed_fin_extension Z cr base tc.1 (tc.1 R tc.2.1)
  have pp := pair_closed Z dcl pc pr pair
  have ptc : Tc_d p S := by
    obtain ⟨p',h,t⟩ := base
    have eq := Z.1.eq_of_same_members p p' (fun x => (pair x).trans (h x).symm)
    exact eq.symm ▸ t
  let ψ : UnarySchema 1 := ⟨closedₛ tc_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => p,fun _ => S⟩
  refine ⟨dcl ψ ρ S (fun _ => pp) (fun y => (UnarySchema.read_open _ _ ρ y).trans
    ((tc_sat_l (ρ.push y) (.bound 1) .newest).trans
      ⟨fun hy => tc_unique_l Z.1 hy ptc,fun eq => eq.symm ▸ ptc⟩)),?_⟩
  intro x hx
  rcases cover x hx with hu|rfl|rfl|rfl
  · exact pu x hu
  · exact pc
  · exact pr
  · exact pp

theorem named_generators_tarski_vaught {w R C S : M.Domain} (real : Baire_d I w R)
    (standard : Omega_std_d w) (cr : M.MemberSubset C R) (base : Seed (M:=M) C R S)
    {P : M.Domain → Prop} (dcl : UniqueClosed P) (pc : P C)
    (reals : ∀ r, M.mem r R → P r) (construct : ∀ x, La_d S x)
    {n} (φ : UnarySchema n) (ρ : Env M n) (ps : ∀ i, P (ρ.bound i))
    (yes : ∃ x, φ.denote ρ x) : ∃ x, φ.denote ρ x ∧ P x := by
  obtain ⟨sp,seed⟩ := named_generators_contain_seed Z real standard cr base dcl pc reals
  exact named_seed_tarski_vaught Z φ ρ P dcl sp seed real.1 standard construct yes ps

#print axioms named_generators_tarski_vaught
end UltimateL.Intro.RankMarker.SteelCaseTwo
