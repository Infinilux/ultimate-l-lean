import UltimateL_WoodinScaleSameRealsLimit
import YesMetaZFC.SetTheory.Ord.FirstCrossing

/-! # Eventual stabilization implies the internal diagonal scale test

The eventual value at each position and its least cutoff are selected
by unique Replacement. The finitely many cutoffs below each internal
natural number have an internal natural-number bound. Reindex the
given real sequence at the least such bounds; no countable choice and
no assumption of external standardness of ω are used.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Relative
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate ScaleStableAt_d / scaleStableAt_m (w a G i z b m) in M :=
  ⟪∀ n ∈ w, m ⊆ n → ∀ y, rd_entry0_sat_l(n,y,a) →
    ∃ g, rd_entry0_sat_l(y,g,G) ∧ rd_entry0_sat_l(i,z,y) ∧ rd_entry0_sat_l(i,b,g)⟫

private set_predicate ScaleCutoff_d / scaleCutoff_m (w a G x h i m) in M :=
  ⟪∃ z b, rd_entry0_sat_l(i,z,x) ∧ rd_entry0_sat_l(i,b,h) ∧
    ScaleStableAt_d(w,a,G,i,z,b,m)⟫

private set_predicate ScaleCutoffLeast_d / scaleCutoffLeast_m (w a G x h i m) in M :=
  ⟪ScaleCutoff_d(w,a,G,x,h,i,m) ∧ ∀ j ∈ m, ¬ ScaleCutoff_d(w,a,G,x,h,i,j)⟫

private set_predicate UniformCutoff_d / uniformCutoff_m (C n m) in M :=
  ⟪∀ i ∈ n, ∀ k, rd_entry0_sat_l(i,k,C) → k ∈ m⟫

private set_predicate LeastUniformCutoff_d / leastUniformCutoff_m (C n m) in M :=
  ⟪UniformCutoff_d(C,n,m) ∧ ∀ j ∈ m, ¬ UniformCutoff_d(C,n,j)⟫

include Z in
/-- From pointwise eventual stabilization, recover the actual
eventual ordinal-vector graph and a sequence reindexed along
simultaneous finite cutoffs. This passage is entirely inside ZF. -/
theorem scale_reindex_by_least_cutoffs {w κ U G : M.Domain}
    (hw : M.IsOmega w)
    (single : ∀ x h g, Rd_entry_d x h G → Rd_entry_d x g G → h = g)
    (typed : ∀ x h, Rd_entry_d x h G → Fn0_d w κ h)
    (graphTotal : ∀ y, M.mem y U → ∃ g, Rd_entry_d y g G)
    {x a : M.Domain} (fx : Fn0_d w w x) (fa : Fn0_d w U a)
    (eventual : ∀ i, M.mem i w → ∃ z b m, Rd_entry_d i z x ∧ M.mem b κ ∧ M.mem m w ∧
      ∀ n, M.mem n w → M.MemberSubset m n → ∀ y, Rd_entry_d n y a →
        ∃ g, Rd_entry_d y g G ∧ Rd_entry_d i z y ∧ Rd_entry_d i b g) :
    ∃ h A, Fn0_d w κ h ∧ Fn0_d w U A ∧
      ∀ n, M.mem n w → ∀ y, Rd_entry_d n y A →
        ∃ g, Rd_entry_d y g G ∧ ∀ i, M.mem i n → ∀ p q,
          Rd_entry_d i p x → Rd_entry_d i q h → Rd_entry_d i p y ∧ Rd_entry_d i q g := by
  let ow := hw.isOrdinal K
  have cmp {a b} (aw : M.mem a w) (bw : M.mem b w) :
      ∃ t, M.mem t w ∧ M.MemberSubset a t ∧ M.MemberSubset b t := by
    rcases ow.compare_eq_l Z.1 aw bw with rfl | ab | ba
    · exact ⟨a,aw,fun _ => id,fun _ => id⟩
    · exact ⟨b,bw,(ow.mem bw).transitive.memberSubset ab,fun _ => id⟩
    · exact ⟨a,aw,fun _ => id,(ow.mem aw).transitive.memberSubset ba⟩
  have same {i z b m z' b' m' : M.Domain} (mw : M.mem m w) (mw' : M.mem m' w)
      (h : ScaleStableAt_d w a G i z b m) (h' : ScaleStableAt_d w a G i z' b' m') : b = b' := by
    obtain ⟨n,nw,s,t⟩ := cmp mw mw'
    obtain ⟨y,_,ny⟩ := fa.2.1 n nw
    obtain ⟨g,yg,_,ib⟩ := h n nw s y ny
    obtain ⟨g',yg',_,ib'⟩ := h' n nw t y ny
    obtain rfl := single _ _ _ yg yg'
    exact (fn0_function_l K (typed y g yg)).1.2 _ _ _ ib ib'
  obtainₛ h, hf, readH := ⟪i ∈ w ↦ b ∈ κ | b ∈ κ ∧ ∃ z, ∃ m ∈ w,
    rd_entry0_sat_l(i,z,x) ∧ ScaleStableAt_d(w,a,G,i,z,b,m)⟫ using I
  case total =>
    intro i iw
    obtain ⟨z,b,m,iz,bκ,mw,j⟩ := eventual i iw
    exact ⟨b,bκ,z,m,mw,iz,j⟩
  case unique =>
    rintro i _ b b' ⟨_,z,m,mw,_,j⟩ ⟨_,z',m',mw',_,j'⟩
    exact same mw mw' j j'
  obtainₛ C, cf, readC := ⟪i ∈ w ↦ m ∈ w | m ∈ w ∧ ScaleCutoffLeast_d(w,a,G,x,h,i,m)⟫ using I
  case total =>
    intro i iw
    obtain ⟨b,_,ib⟩ := hf.2.2 i iw
    obtain ⟨_,z,m,mw,iz,mat⟩ := ((readH i b).mp ib).2
    obtainₛ D, d := ⟪m ∈ w | ScaleCutoff_d(w,a,G,x,h,i,m)⟫
    obtain ⟨n,nd,min⟩ := KP.mem_minimal_exists_d K ⟨m,(d m).mpr ⟨mw,z,b,iz,ib,mat⟩⟩
    obtain ⟨nw,s⟩ := (d n).mp nd
    exact ⟨n,nw,s,fun k kn h => min k ((d k).mpr ⟨ow.transitive n nw k kn,h⟩) kn⟩
  case unique =>
    rintro i _ m n ⟨mw,hm,jm⟩ ⟨nw,hn,jn⟩
    rcases ow.compare_eq_l Z.1 mw nw with eq | mn | nm
    · exact eq
    · exact (jn m mn hm).elim
    · exact (jm n nm hn).elim
  obtainₛ A, af, readA := ⟪n ∈ w ↦ y ∈ U | ∃ m ∈ w,
    LeastUniformCutoff_d(C,n,m) ∧ rd_entry0_sat_l(m,y,a)⟫ using I
  case total =>
    intro n nw
    obtain ⟨m,mw,bound⟩ := ZF.omega_prefix_bound_l Z hw cf nw
    obtainₛ D, tab := ⟪m ∈ w | UniformCutoff_d(C,n,m)⟫
    obtain ⟨k,kd,min⟩ := KP.mem_minimal_exists_d K ⟨m,(tab m).mpr ⟨mw,
      fun i in' v iv => bound i v (.inl in') iv⟩⟩
    obtain ⟨kw,good⟩ := (tab k).mp kd
    obtain ⟨y,_,ky⟩ := fa.2.1 k kw
    exact ⟨y,k,kw,⟨good,fun j jk bad => min j ((tab j).mpr ⟨ow.transitive k kw j jk,bad⟩) jk⟩,ky⟩
  case unique =>
    rintro n _ y z ⟨m,mw,⟨hm,jm⟩,my⟩ ⟨k,kw,⟨hk,jk⟩,kz⟩
    rcases ow.compare_eq_l Z.1 mw kw with rfl | mk | km
    · exact (fn0_function_l K fa).1.2 _ _ _ my kz
    · exact (jk m mk hm).elim
    · exact (jm k km hk).elim
  case bound =>
    rintro _ y _ ⟨m,_,_,my⟩
    exact (fa.bound_l my).2
  refine ⟨h,A,fn0_of_function_l K hf,fn0_of_function_l K af,?_⟩
  intro n nw y ny
  obtain ⟨m,mw,⟨bound,_⟩,my⟩ := ((readA n y).mp ny).2
  obtain ⟨g,yg⟩ := graphTotal y (fa.bound_l my).2
  refine ⟨g,yg,?_⟩
  intro i in' p q ip iq
  obtain ⟨k,_,ik⟩ := cf.2.2 i (ow.transitive n nw i in')
  obtain ⟨_,⟨z,b,iz,ib,mat⟩,_⟩ := ((readC i k).mp ik).2
  obtain ⟨g',yg',iyp,iyq⟩ := mat m mw ((ow.mem mw).transitive.memberSubset (bound i in' k ik)) y my
  obtain rfl := single _ _ _ yg' yg
  exact ⟨(fn0_function_l K fx).1.2 _ _ _ iz ip ▸ iyp,hf.1.2 _ _ _ ib iq ▸ iyq⟩

include Z in
/-- Where every point has one typed vector, validity on matching
diagonal approximants already yields the usual eventual-coordinate
membership law. -/
theorem scale_coordinate_limit_of_diagonal {w κ U G : M.Domain}
    (hw : M.IsOmega w)
    (single : ∀ x h g, Rd_entry_d x h G → Rd_entry_d x g G → h = g)
    (typed : ∀ x h, Rd_entry_d x h G → Fn0_d w κ h)
    (graphTotal : ∀ y, M.mem y U → ∃ g, Rd_entry_d y g G)
    (diag : ScaleLimitLaw w κ U G) :
    ScaleCoordinateLimit w κ U G := by
  intro x a fx fa ev
  obtain ⟨h,A,hf,af,loc⟩ := scale_reindex_by_least_cutoffs Z hw single typed graphTotal fx fa ev
  exact diag x h A fx hf af loc

#print axioms scale_reindex_by_least_cutoffs
#print axioms scale_coordinate_limit_of_diagonal

end UltimateL.Intro.WeakCollapse
