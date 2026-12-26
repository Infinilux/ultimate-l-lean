import UltimateL_RQWordSystem

/-! # Recover a single graph on words from the Steel orbit pool

Restrict the pool on (label,length) to the diagonal prescribed by the word.
The real-dependent internal towers constructed by the BaseHit proof agree
with this restriction, including on reals outside the represented set.
-/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w P Y p Q S G R T L J : M.Domain}

variable {A κ W U π Idx : M.Domain}
    {d : RQNodeData (M := M) w R A κ} (m : InternalLabelMaps (M := M) d)

include Z in
theorem diagonal (prod : M.IsCartesianProduct I Idx w w) (fn : Fn0_d Idx U π) :
    ∃ G, Fn0_d m.Pref U G ∧ ∀ k s μ, M.mem k w → Fn0_d k w s → Rd_entry_d s μ G →
      ∃ l q, Rd_entry_d s l m.L ∧ KPair_d M q l k ∧ Rd_entry_d q μ π := by
  let H := m.Pref
  let L := m.L
  obtainₛ (point) G,fg,law := ⟪s ∈ H ↦ μ ∈ U |
    ∃ k ∈ w, fn0_sat_l(k,w,s) ∧ ∃ l q, rd_entry0_sat_l(s,l,L) ∧
      kpair0_sat_l(q,l,k) ∧ rd_entry0_sat_l(q,μ,π)⟫ using I
  case value =>
    intro s hs
    obtain ⟨k,hk,fs⟩ := (m.mem_Pref s).mp hs
    obtain ⟨l,hl,sl⟩ := m.labelFn.2.1 s hs
    obtain ⟨q,hq⟩ := I.total l k
    obtain ⟨μ,hμ,qm⟩ := fn.2.1 q ((prod q).mpr ⟨l,hl,k,hk,hq⟩)
    refine ⟨μ,hμ,⟨k,hk,fs,l,q,sl,hq,qm⟩,?_⟩
    rintro ν ⟨n,_,fs',r,b,sr,hb,bn⟩
    obtain rfl := fs'.domain_eq_l Z.1 fs
    obtain rfl := unique_edge m.labelFn sr sl
    obtain rfl := I.unique hb hq
    exact unique_edge fn qm bn
  refine ⟨G,fn0_of_function_l K fg,?_⟩
  intro k s μ _ fs sm
  obtain ⟨_,n,_,fs',h⟩ := (law s μ).mp sm
  exact fs'.domain_eq_l Z.1 fs ▸ h

variable (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "IC" => kp_pair_l (ZF.modelsKP ZC)

theorem of_represents (real : Baire_d IC w R) (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (rep : Represents (M := M) w R A κ) : Homogeneous (M := M) w R A κ := by
  let Z := ZC
  let kp := ZF.modelsKP Z
  let d := rep.toRQNodeData
  obtain ⟨m⟩ := d.buildInternalLabelMaps Z
  obtain ⟨Q,S,D,pair,words,_,sound,hit⟩ := d.exists_base_hit C real.1 real ok wk m
  obtain ⟨H,W,space,seq,slices,_,recurs⟩ := internal_orbit_family_exists Z real.1 d.projection
  obtain ⟨idw,fi⟩ := ZF.exists_identityBijection Z IC w
  have hid : M.mem idw R := (real.2 idw).mpr fi.1.1
  obtain ⟨initial⟩ := m.buildRealTower Z real d hid
  obtain ⟨Idx,U,π,_,_,_,idx,_,_,fπ,rows₀,onto,_,_,_,_,_,_,pool⟩ :=
    initial.buildTdTower_from_orbit Z real.1 real d m hid space seq slices recurs
  obtain ⟨G,fg,read⟩ := diagonal Z m idx fπ
  have row (k s μ : M.Domain) (hk : M.mem k w) (fs : Fn0_d k w s)
      (sm : Rd_entry_d s μ G) :
      ∃ l X g ν, Rd_entry_d s l m.L ∧ IsOrbitSlice_d d.X W k g ∧ Rq_words_d k d.X X ∧
        Rd_entry_d l ν d.G ∧ Ed_push_d d.X X ν g μ := by
    obtain ⟨l,q,sl,hq,qm⟩ := read k s μ hk fs sm
    obtain ⟨_,_,r,_,n,_,X,g,ν,hq',slc,ws,rn,push⟩ := (rows₀ q μ).mp qm
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ hq' hq
    exact ⟨_,_,_,_,sl,slc,ws,rn,push⟩
  refine ⟨d.X,m.Pref,U,G,m.mem_Pref,fg,?_,?_⟩
  · intro k s μ hk fs sm
    obtain ⟨l,X,g,ν,sl,⟨_,Y,ys,fn⟩,ws,ln,push⟩ := row k s μ hk fs sm
    have eq := Z.1.eq_of_same_members Y X fun a => (ys a).trans (ws a).symm
    subst Y
    let i : NodeIndex (M := M) w := ⟨l,(m.labelFn.bound_l sl).2⟩
    obtain rfl := unique_edge d.measureGraph ln (d.measureRows i)
    obtain ⟨V,p',v⟩ := d.pushforward_complete Z ok i fn
    have same := Z.1.eq_of_same_members V μ fun E => (p' E).trans (push E).symm
    exact ⟨X,ws,same ▸ v⟩
  intro x hx
  obtain ⟨tw⟩ := m.buildRealTower Z real d hx
  obtain ⟨J,V,ρ,_,N,_,prod,_,_,fρ,rows,onto',_,_,fn,spec,_,coh,_⟩ :=
    tw.buildTdTower_from_orbit Z real.1 real d m hx space seq slices recurs
  have same : J = Idx := Z.1.eq_of_same_members J Idx fun a => (prod a).trans (idx a).symm
  rw [same] at fρ rows onto'
  have pool_eq := orbit_pool_eq Z seq d.measureGraph fπ fρ rows₀ rows onto onto'
  subst V
  refine ⟨N,fn,?_,coh,?_⟩
  · intro k s μ hk fs sx sm
    obtain ⟨l,X,g,ν,sl,slc,ws,ln,push⟩ := row k s μ hk fs sm
    have kl := (tw.labelTower_spec k l).mpr
      ⟨s,(tw.prefix_spec _ _).mpr ⟨hk,fs,sx⟩,sl⟩
    exact (spec k μ).mpr ⟨l,X,g,ν,hk,kl,slc,ws,ln,push⟩
  have sections : ∀ n, M.mem n w → ∃ E, Td_section_test_d w d.X Q D x N n E :=
    (tw.sections_iff_buildTdTower_base_preimage Z seq fn spec).mpr
      (hit x hx tw W seq slices recurs)
  constructor
  · intro xa
    obtain ⟨θ,hart⟩ := ZF.exists_hartogsNumber Z IC H
    have cand : Rq_candidate_d w d.X Q D x N :=
      ⟨fun n _ e => sections n (fn.bound_l e).1,coh⟩
    have tower := cand.tower_l Z ((pool.toCompletePool Z d ok).countably_complete_l wk) fn
    exact rq_thread_complete_of_mem_A_pullback Z C real.1 space hart.1
      (hart.not_cardinalLessOrEqual kp) tower tw seq slices
      (fun k n g h hk hn sn kg nh => recurs k n g h hk hn sn kg.1 nh.1) spec hx xa
  · intro complete
    have measured : Td_measured_projection_d w d.X Q D U x := ⟨N,fn,sections,coh,complete⟩
    exact sound x hx (measured.branch_l Z C real.1 pair words
      (fn0_of_function_l kp ((real.2 x).mp hx)))

end UltimateL.Sealing.Measure.Word
