import UltimateL_WoodinGHBoundedGeneratorCode
import UltimateL_WoodinGHSteelTrangInnerPowerset

/-! In the actual N=L(A,R), a strictly bounded absolute ordinal packet
for A yields N=L(P(γ)) with γ<Θ and the *native* powerset.
The real set is reconstructed from natural ordinal graph codes; the
original A is reconstructed by the exact Boolean read, not supplied
as a parameter to the target inner model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 4000000 in
theorem gh_bounded_generator_powerset {w R A S θ : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (hA : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (all : ∀ y, La_d S y)
    (packet : GhBoundedInfinityBorel Z R θ A) :
    ∃ γ Q T, M.mem γ θ ∧ M.IsPowerSetOf Q γ ∧
      (∃ _s : Seed (M:=M) Q Q T, ∀ y, La_d T y) := by
  obtain ⟨τ,P,tt,ot,psub,_,abs⟩ := packet
  obtain ⟨i,it⟩ := th.2.1.1
  obtain ⟨κ,_,_,wk,kt,_,_,_⟩ := gh_reflecting_ranks Z real th it R
  have wt := th.1.transitive κ kt w wk
  have ow := real.1.isOrdinal K
  obtain ⟨γ,γt,gw,gτ⟩ : ∃ γ, M.mem γ θ ∧ M.MemberSubset w γ ∧ M.MemberSubset τ γ := by
    rcases KP.ordinal_trichotomy_l K ow ot with eq|lt|gt
    · exact ⟨w,wt,fun _ h => h,eq.symm ▸ (fun _ h => h)⟩
    · exact ⟨τ,tt,ot.transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨w,wt,fun _ h => h,ow.transitive.memberSubset gt⟩
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z γ
  obtain ⟨T,s⟩ := seed_exists Z Q Q
  let L := relativeModel Z T
  let V := la_model_zf_l T Z s.transitive
  let h := la_inner_l Z s.transitive
  let e : FullMap L M := ⟨Subtype.val,h.inj,h.full⟩
  let I := kp_pair_l (ZF.modelsKP V)
  have qmem {x} (xq : M.mem x Q) : La_d T x :=
    la_transitive_l T (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) xq
  obtain ⟨v,hv⟩ := ZF.exists_omega V
  have hv' := image_omega_kp_l e.map e.inj e.full V K hv
  have veq : e.map v = w := hv'.eq_l Z.1 real.1
  have rl (r : M.Domain) (rr : M.mem r R) : La_d T r := by
    have rf := (real.2 r).mp rr
    obtain ⟨C,_,sp⟩ := gh_field_encode Z (l:=false) (r:=false) real.1
      (show GhAddrDomain Z false w w from ow) (show GhAddrDomain Z false w w from ow) (H:=r) (by
        intro p pr
        obtain ⟨a,b,pp⟩ := rf.1.1 p pr
        have ab : Rd_entry_d a b r := ⟨p,pp,pr⟩
        exact ⟨a,rf.input_mem_of_pairMember ab,b,rf.output_mem_of_pairMember ab,pp⟩)
    have cw : M.MemberSubset C w := by
      intro n nc
      obtain ⟨p,pr,a,b,u,z,pp,au,bz,uz⟩ := (sp.2 n).mp nc
      obtain ⟨a',aw,b',bw,pp'⟩ := sp.1 p pr
      obtain ⟨rfl,rfl⟩ := J.injective pp pp'
      exact oc_pair_natural_l J Z real.1 ((show a=u from au) ▸ aw) ((show b=z from bz) ▸ bw) uz
    let c : L.Domain := ⟨C,qmem ((pow C).mpr fun n nc => gw n (cw n nc))⟩
    obtain ⟨r',rr',_⟩ := gh_field_decode Z V e hv
      (show GhAddrDomain V false v v from hv.isOrdinal (ZF.modelsKP V))
      (show GhAddrDomain V false v v from hv.isOrdinal (ZF.modelsKP V))
      (by simpa only [veq] using sp : GhEdgeSpec Z false false (e.map v) (e.map v) (e.map v) (e.map c) r)
    exact rr' ▸ r'.property
  obtain ⟨R',ba'⟩ := ZF.exists_functionSpace V I v v
  have eqR : e.map R' = R := by
    have fn (x : L.Domain) : Fn0_d v v x ↔ Fn0_d w w (e.map x) := by
      let ρ : Env L 2 := ⟨fun i => [v,x].get i, fun _ => x⟩
      have read := (fn0_sat_l V.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
        ((delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).trans
          (fn0_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 0) (.bound 1)))
      change Fn0_d v v x ↔ Fn0_d (e.map v) (e.map v) (e.map x) at read
      simpa only [veq] using read
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xx
      obtain ⟨y,yr,rfl⟩ := (e.full R' x).mp xx
      exact (real.2 _).mpr (fn0_function_l K ((fn y).mp (fn0_of_function_l (ZF.modelsKP V) ((ba' y).mp yr))))
    · intro xr
      let y : L.Domain := ⟨x,rl x xr⟩
      have yr := (ba' y).mpr (fn0_function_l (ZF.modelsKP V) ((fn y).mpr (fn0_of_function_l K ((real.2 x).mp xr))))
      exact e.mem.mpr yr
  let p : L.Domain := ⟨P,qmem ((pow P).mpr fun i ip => gτ i (psub i ip))⟩
  let φ : UnarySchema 1 := ⟨closedₛ ghPureBooleanHit_m (.bound 1) .newest⟩
  let ρ : Env L 1 := ⟨fun _ => p,fun _ => p⟩
  have sat x : φ.denote ρ x ↔ GhPureBooleanHit V p x := by
    simp only [schema_eval,φ,ghPureBooleanHit_sat_l V]
    rfl
  obtain ⟨B,read⟩ := ZF.separation_exists_d V φ ρ R'
  have eqA : e.map B = A := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro xb
      obtain ⟨y,yb,rfl⟩ := (e.full B x).mp xb
      obtain ⟨yr,yhit⟩ := (read y).mp yb
      exact (abs L V e h p y rfl (eqR ▸ e.mem.mpr yr)).mpr ((sat y).mp yhit)
    · intro xa
      have xr : M.mem x R := by
        -- The code defines a real set; the generator is supplied as such.
        exact hA _ xa
      let y : L.Domain := ⟨x,rl x xr⟩
      have yr : L.mem y R' := e.mem.mp (eqR.symm ▸ xr)
      exact e.mem.mpr ((read y).mpr ⟨yr,(sat y).mpr ((abs L V e h p y rfl xr).mp xa)⟩)
  have rs : La_d T R := eqR ▸ R'.property
  have as : La_d T A := eqA ▸ B.property
  exact ⟨γ,Q,T,γt,pow,s,fun x => gh_steel_trang_seed_inclusion Z seed s.transitive as rs x (all x)⟩

#print axioms gh_bounded_generator_powerset
/-- The same original trace N is generated by its own power set of a
single bounded ordinal. No reverse-forcing witness or SCS reflection
enters this conclusion. -/
theorem gh_traced_bounded_native_powerset_checked :
    GhTraced fun {L} Z R => ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∃ γ Q T, L.mem γ θ ∧ L.IsPowerSetOf Q γ ∧
        (∃ _s : Seed (M:=L) Q Q T, ∀ y, La_d T y) := by
  intro V C count pc tr w R A S real sub ub seed D θ th
  let L := relativeModel D S
  let W := la_model_zf_l S D seed.transitive
  let r := seed.real D
  let a : L.Domain := ⟨A,seed.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists W a r
  have all : ∀ y : L.Domain, La_d s y := by
    have eq : s.val = S := (hs.image D W (la_inner_l D seed.transitive)).unique D seed
    have same : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eq
    rw [same]
    exact la_model_all_l D seed.transitive
  obtain ⟨v,nr⟩ := Wadge.reflect_reals D W (la_inner_l D seed.transitive) (r:=r) real
  have ar : L.MemberSubset a r := fun x hx => sub x.val hx
  have pkt := gh_traced_bounded_infinity_borel_checked V C count pc tr real sub ub seed θ th a ar
  exact gh_bounded_generator_powerset W nr th ar hs all pkt

#print axioms gh_traced_bounded_native_powerset_checked
end UltimateL.Intro.RankMarker
