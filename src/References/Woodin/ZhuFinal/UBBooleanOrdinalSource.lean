import UBBooleanOrdinalTreeRank
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem ordinal_suslin_uniform_section_rank {w A Y F T R d V τ : M.Domain}
    (hw : M.IsOmega w) (oτ : M.IsOrdinal τ) (ha : M.CardinalLessOrEqual I F τ) (real : Baire_d I w A)
    (left : Tp_left_d I Y w d) (space : Fseq_space_d I w Y F)
    (reals : Fseq_space_d I w w R) (tree : Tree_d F T)
    (read : ∀ x, M.mem x V ↔ M.mem x A ∧ ¬ Tp_projection_d I w w Y F T x) :
    ∃ Θ, M.IsOrdinal Θ ∧
      ∀ x, M.mem x V → ∃ h S G, M.mem h Θ ∧ SuslinSection Z d T x S ∧ Cg_rank_d w Y S h G := by
  have total x (xV : M.mem x V) : ∃ h, SuslinUniformWitness Z w Y d T x h := by
    obtain ⟨xr,no⟩ := (read x).mp xV
    have fx := (real.2 x).mp xr
    obtain ⟨S,sc,ts,br⟩ := suslin_section_exists Z hw left space reals tree fx
    obtain ⟨h,G,rk,_⟩ := ordinal_tree_rank_onto_l Z hw oτ ha space ts (fun q fq hb =>
      no ⟨q,fq,(br q fq).mp hb |>.1,(br q fq).mp hb |>.2⟩)
    exact ⟨h,rk.ordinal,S,G,sc,rk⟩
  let φ : BinarySchema 4 := ⟨closedₛ suslinUniformWitness_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[T,d,Y,w].get i,fun _=>w⟩
  have sat x h : φ.denote ρ x h ↔ SuslinUniformWitness Z w Y d T x h := by
    exact suslinUniformWitness_sat_l Z ((ρ.push x).push h) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨U,coll⟩ := ZF.collection_exists_d Z φ ρ V (fun x xv=>(total x xv).imp fun h hh=>(sat x h).mpr hh)
  obtain ⟨W,tr,uw⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) U
  obtain ⟨Θ,oΘ,part⟩ := KP.ordinal_part_l K tr
  refine ⟨Θ,oΘ,fun x xv=>?_⟩
  obtain ⟨h,hu,hh⟩ := coll x xv
  obtain ⟨oh,S,G,sec,rk⟩ := (sat x h).mp hh
  exact ⟨h,S,G,(part h).mpr ⟨tr U uw h hu,oh⟩,sec,rk⟩

include Z in
/-- Every real projection of an arbitrary actual ordinal tree has
one wellfounded infinitary Boolean diagram. The source tree can
have branches; only the new ordinal-stage graph is wellfounded. -/
theorem ordinal_suslin_finite_boolean_diagram_of_dictionary {w A Y F T R h τ : M.Domain}
    (hw : M.IsOmega w) (real : Baire_d I w A)
    (prod : M.IsCartesianProduct I Y w R)
    (space : Fseq_space_d I w Y F)
    (tree : Tree_d F T) (bij : M.IsSetBijectionFromTo I h τ F)
    (oτ : M.IsOrdinal τ) :
    ∃ κ U E N L p, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧ M.mem p U ∧ Wf_rel_d U E ∧
      (∀ p t, Rd_entry_d p t L → ∃ n, M.mem n w ∧ Fn0_d n w t) ∧
      ∀ x, M.mem x A → ∀ V, Bsem_d I U E N L x V →
        (M.mem p V ↔ Tp_projection_d I w w Y F T x) := by
  classical
  obtain ⟨dleft,left⟩ := tp_left_l I Z prod
  obtain ⟨Re,reals⟩ := ZF.fseq_space_exists_l I Z hw w
  by_cases ne : ∃ s, M.mem s T
  · obtain ⟨r,re,rw⟩ := hw.1.1
    have root : M.mem r T := by
      obtain ⟨s,st⟩ := ne
      exact tree.2 s st r ((space r).mpr ⟨r,rw,ds_empty_fun_l I re⟩) (fun z zr=>(re z zr).elim)
    obtainₛ B,cut := ⟪x ∈ A | ¬ Tp_projection_d(w,w,Y,F,T,x)⟫
    obtain ⟨g,inv⟩ := ZF.exists_inverseBijection Z I bij
    have small : M.CardinalLessOrEqual I F τ := ⟨g,inv.1⟩
    obtain ⟨Θ,oΘ,uniform⟩ := ordinal_suslin_uniform_section_rank Z hw oτ small real left space reals tree cut
    obtain ⟨H,oH,succ⟩ := KP.ordinal_successor_l K oΘ
    obtain ⟨κ,k,U,a,b,c,d,E,N,L,oκ,uκ,D⟩ := actual_boolean_diagram Z hw bij oτ oH space reals tree left
    obtain ⟨p,pu,pa⟩ := diagram_address Z D D.cK succ.predecessor_mem root
    refine ⟨κ,U,E,N,L,p,oκ,uκ,pu,D.well,?_,fun x xr V sem=>?_⟩
    · intro p t pt
      obtain ⟨pu,α,s,pa,rc⟩ := (D.labels p t).mp pt
      obtain ⟨j,jk,β,βH,s',st,ps'⟩ := (D.states p).mp pu
      obtain ⟨_,_,rfl⟩ := bool_address_inj Z bij pa ps'
      obtain ⟨n,nw,sf⟩ := (space s).mp (tree.1 s st)
      exact ⟨n,nw,fn0_of_function_l K (rc.function_l I Z left.1 sf)⟩
    · refine (bool_true_at Z bij pa).symm.trans ⟨?_,?_⟩
      · intro live
        apply Classical.byContradiction
        intro no
        obtain ⟨ξ,S,G,ξΘ,sc,rk⟩ := uniform x ((cut x).mpr ⟨xr,no⟩)
        have cr := (bool_diagram_semantics Z D sem Θ succ.predecessor_mem r root).2.2.2.mp live |>.1
        have rs := (sc r).mpr ⟨root,cr⟩
        obtain ⟨j,jξ,rj⟩ := rk.function.2.1 r rs
        have jΘ := oΘ.transitive ξ ξΘ j jξ
        exact boolean_live_rank Z D sem sc rk Θ succ.predecessor_mem r root j rj jΘ live
      · rintro ⟨q,qf,br,xq⟩
        exact boolean_live_branch Z D sem hw space left qf br xq Θ succ.predecessor_mem r root (fun z zr=>(re z zr).elim)
  · obtain ⟨r,empty,rw⟩ := hw.1.1
    obtain ⟨κ,oκ,rs⟩ := KP.ordinal_successor_l K ((hw.isOrdinal K).mem rw)
    have wf : Wf_rel_d κ r := by
      intro B sub neB
      obtain ⟨z,zB⟩ := neB
      exact ⟨z,zB,fun y _ ⟨p,_,pr⟩=>empty p pr⟩
    refine ⟨κ,κ,r,r,r,r,oκ,fun _ h=>h,rs.predecessor_mem,wf,fun p t ⟨z,_,ze'⟩=>(empty z ze').elim,fun x xr V sem=>?_⟩
    constructor
    · intro rv
      have h := (bsem_node_l I sem rs.predecessor_mem).mp rv
      rcases h with ⟨s,⟨p,_,pr⟩,_⟩|⟨n,_⟩|⟨_,q,qu,⟨p,_,pr⟩,_⟩
      · exact (empty p pr).elim
      · exact (empty r n).elim
      · exact (empty p pr).elim
    · rintro ⟨q,qf,br,xq⟩
      obtain ⟨z,ze,zw⟩ := hw.1.1
      exact (ne ⟨z,br z ((space z).mpr ⟨z,zw,ds_empty_fun_l I ze⟩) (fun p zp=>(ze p zp).elim)⟩).elim


include Z in
theorem ordinal_suslin_finite_boolean_diagram {w R Λ Y F T : M.Domain}
    (real : Baire_d I w R)
    (oΛ : M.IsOrdinal Λ) (pair : M.IsCartesianProduct I Y w Λ)
    (fs : Fseq_space_d I w Y F) (tree : Tree_d F T) :
    ∃ κ U E N L p, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧ M.mem p U ∧ Wf_rel_d U E ∧
      (∀ p t, Rd_entry_d p t L → ∃ n, M.mem n w ∧ Fn0_d n w t) ∧
      ∀ x, M.mem x R → ∀ V, Bsem_d I U E N L x V →
        (M.mem p V ↔ Tp_projection_d I w w Y F T x) := by
  obtain ⟨_,_,τ,h,oτ,_,bij⟩ := boolean_word_dictionary Z real.1 oΛ pair fs
  exact ordinal_suslin_finite_boolean_diagram_of_dictionary Z real.1 real pair fs tree bij oτ


#print axioms ordinal_suslin_uniform_section_rank
#print axioms ordinal_suslin_finite_boolean_diagram
end UltimateL.HODSeat.UBScaleSource
