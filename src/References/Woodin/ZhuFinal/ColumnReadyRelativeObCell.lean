import ColumnReadyObCell
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1000000

@[simp] theorem vp_ob_cell_m_freeClosed {n} (V S p a B b q : Term n)
    (vc:V.freeSupport=[]) (sc:S.freeSupport=[]) (pc:p.freeSupport=[]) (ac:a.freeSupport=[])
    (bc:B.freeSupport=[]) (btc:b.freeSupport=[]) (qc:q.freeSupport=[]) :
    (vp_ob_cell_m V S p a B b q).FreeClosed := vp_ob_cell_closed V S p a B b q vc sc pc ac bc btc qc

set_predicate_rule vp_ob_cell_rule := vp_ob_cell_sat
set_predicate VpRelObCell / vp_rel_ob_cell_m (V P y a b q) in M using Z.1,Z satisfies vp_rel_ob_cell_read :=
  ⟪∃S∈V,∃p∈V,∃B∈V,VpBoundedSeed(V,P,y,S)∧kpair0_sat_l(p,P,y)∧
    vp_ob_cell_sat(V,S,p,a,B,b,q)⟫

theorem vp_rel_ob_cell_delta {n} (V P y a b q : Term n) :
    (vp_rel_ob_cell_m V P y a b q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (vp_bounded_seed_delta ..)
    (.conj (kpair0_delta_l ..) (vp_ob_cell_delta ..)))))

include Z in
theorem vp_rel_ob_cell_ord {V P y a b q : M.Domain} (h : VpRelObCell V P y a b q) :
    M.mem b V∧M.mem q V∧M.IsOrdinal b∧M.IsOrdinal q := by
  obtain ⟨_,_,_,_,_,_,_,_,cell⟩ := h
  obtain ⟨_,bv,qv,_,lev,_,_,ob⟩ := cell
  exact ⟨bv,qv,lev.1,vp_ob_in_ordinal Z ob⟩

theorem vp_rel_ob_cell_exists {V P y a w κ l C S : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l) (wl : M.mem w l)
    (ps : M.MemberSubset P κ) (yf : Fn0_d w w y)
    (seed : Seed (M:=M) P y S) (ha : La_d S a)
    (ct : M.TransitiveSet C) (ac : M.mem a C) (sz : M.CardinalLessOrEqual I C κ)
    (vt : M.TransitiveSet V)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V) :
    ∃b q,VpRelObCell V P y a b q := by
  obtain ⟨p,pair⟩ := I.total P y
  obtain ⟨B,b,q,bv,bbv,qv,bt,lev,height,⟨sb,ready⟩,ob⟩ :=
    vp_bounded_relative_ob_witness Z hw kc lc kl wl ps yf seed pair ha ct ac sz vt envelope
  obtain ⟨_,_,pb,_,_⟩ := vp_ob_in_iff.mp ob
  exact ⟨b,q,S,vt B bv S sb,p,vt B bv p pb,B,bv,
    (vp_bounded_seed_iff Z hw kc lc kl vt envelope ps yf).mpr seed,pair,
    bv,bbv,qv,bt,lev,height,⟨sb,ready⟩,ob⟩

theorem vp_rel_ob_cell_unique {V P y a a' b q w κ l : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l)
    (vt : M.TransitiveSet V)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V)
    (ps : M.MemberSubset P κ) (yf : Fn0_d w w y)
    (h : VpRelObCell V P y a b q) (h' : VpRelObCell V P y a' b q) : a=a' := by
  obtain ⟨S,_,p,_,B,_,seed,pair,cell⟩ := h
  obtain ⟨S',_,p',_,B',_,seed',pair',cell'⟩ := h'
  have hS := (vp_bounded_seed_iff Z (S:=S) hw kc lc kl vt envelope ps yf).mp seed
  have hS' := (vp_bounded_seed_iff Z (S:=S') hw kc lc kl vt envelope ps yf).mp seed'
  obtain rfl := hS'.unique Z hS
  obtain rfl := kpair_unique_l M Z.1 pair pair'
  exact vp_ob_cell_unique Z cell cell'

#print axioms vp_rel_ob_cell_exists
#print axioms vp_rel_ob_cell_unique
end UltimateL.RouteCol

