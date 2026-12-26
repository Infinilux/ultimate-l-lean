import UltimateL_WoodinGHDiagonalPositions

/-! Simultaneous local arena ranks and challenger policies. Canonical
ranks and least legal challenges make every row unique, so ordinary
Replacement suffices in the same N. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSliceLeastMove / ghSliceLeastMove_m (W Y E R s a) in M :=
  ⟪a ∈ Y ∧ GhSafetyReply(W,E,R,s,a) ∧ ∀ b ∈ a, ¬ GhSafetyReply(W,E,R,s,b)⟫

set_predicate GhSliceCanonicalMoves / ghSliceCanonicalMoves_m (W Y E R T) in M :=
  ⟪Fn0_d(W,Y,T) ∧ ∀ s a, rd_entry0_sat_l(s,a,T) → GhSliceLeastMove(W,Y,E,R,s,a)⟫

include Z in
theorem gh_slice_canonical_moves_exists {W Y E R : M.Domain} (ord : M.IsOrdinal Y)
    (ne : ∃ a, M.mem a Y) (G : GhSafetySolution (M:=M) W Y E)
    (r : GhSafetyCanonical (M:=M) W Y E R) :
    ∃ T, GhSliceCanonicalMoves (M:=M) W Y E R T := by
  have all := (gh_safety_canonical_rules Z ne G r).1
  obtainₛ (point) T,tf,read := ⟪s ∈ W ↦ a ∈ Y | GhSliceLeastMove(W,Y,E,R,s,a)⟫ using J
  case value =>
    intro s sw
    obtainₛ B,br := ⟪a ∈ Y | GhSafetyReply(W,E,R,s,a)⟫
    obtain ⟨a,ay,sa⟩ := all s sw
    obtain ⟨b,bb,min⟩ := KP.mem_minimal_exists_d K ⟨a,(br a).mpr ⟨ay,sa⟩⟩
    obtain ⟨by',good⟩ := (br b).mp bb
    refine ⟨b,by',⟨by',good,fun c cb hc => min c ((br c).mpr ⟨ord.transitive b by' c cb,hc⟩) cb⟩,?_⟩
    intro c hc
    rcases ord.compare_eq_l Z.1 by' hc.1 with eq|bc|cb
    · exact eq
    · exact (hc.2.2 b bc good).elim
    · exact (min c ((br c).mpr ⟨hc.1,hc.2.1⟩) cb).elim
  exact ⟨T,fn0_of_function_l K tf,fun s a sa => ((read s a).mp sa).2⟩

include Z in
theorem gh_slice_canonical_moves_unique {W Y E R T T' : M.Domain} (ord : M.IsOrdinal Y)
    (a : GhSliceCanonicalMoves (M:=M) W Y E R T)
    (b : GhSliceCanonicalMoves (M:=M) W Y E R T') : T=T' := by
  have fa := fn0_function_l K a.1
  have fb := fn0_function_l K b.1
  have agree s u v (su : Rd_entry_d s u T) (sv : Rd_entry_d s v T') : u=v := by
    have au := a.2 s u su
    have bv := b.2 s v sv
    rcases ord.compare_eq_l Z.1 au.1 bv.1 with eq|uv|vu
    · exact eq
    · exact (bv.2.2 u uv au.2.1).elim
    · exact (au.2.2 v vu bv.2.1).elim
  apply fa.1.1.eq_of_pairMember_iff Z.1 fb.1.1
  intro s u
  constructor
  · intro su
    obtain ⟨v,_,sv⟩ := fb.2.2 s (fa.input_mem_of_pairMember su)
    exact (agree s u v su sv).symm ▸ sv
  · intro su
    obtain ⟨v,_,sv⟩ := fa.2.2 s (fb.input_mem_of_pairMember su)
    exact (agree s v u sv su) ▸ sv

include Z in
theorem gh_slice_canonical_rank_function {W Y E R : M.Domain}
    (r : GhSafetyCanonical (M:=M) W Y E R) : M.IsSetFunction J R := by
  refine ⟨?_,fun s i j si sj => gh_safety_least_rank_unique Z
    ((gh_safety_canonical_entry Z r).mp si) ((gh_safety_canonical_entry Z r).mp sj)⟩
  intro p pr
  obtain ⟨s,i,ps,_⟩ := (r p).mp pr
  exact ⟨s,i,ps⟩

include Z in
theorem gh_slice_canonical_game {W Y E R T : M.Domain} (ord : M.IsOrdinal Y)
    (ne : ∃ a, M.mem a Y) (r : GhSafetyCanonical (M:=M) W Y E R)
    (t : GhSliceCanonicalMoves (M:=M) W Y E R T) :
    ∃ G : GhSafetySolution (M:=M) W Y E, G.D=R ∧ G.τ=T := by
  obtain ⟨A⟩ := gh_safety_solution Z W E ord ne
  have live := (gh_safety_canonical_rules Z ne A r).2
  let G : GhSafetySolution (M:=M) W Y E :=
    ⟨A.δ,R,T,A.ord,fun s i si =>
      gh_safety_least_rank_bounded Z A ((gh_safety_canonical_entry Z r).mp si),
      t.1,fun s a sa => (t.2 s a sa).2.1,live⟩
  exact ⟨G,rfl,rfl⟩

set_predicate GhSliceAtlasPack / ghSliceAtlasPack_m (p W E R T) in M :=
  ⟪∃ u v, kpair0_sat_l(p,W,u) ∧ kpair0_sat_l(u,E,v) ∧ kpair0_sat_l(v,R,T)⟫

set_predicate GhSliceAtlasRow / ghSliceAtlasRow_m (w X G L Ar Ops V d p) in M using Z :=
  ⟪∃ Y W E R T, rd_entry0_sat_l(d,Y,V) ∧ GhSliceAtlasPack(p,W,E,R,T) ∧
    GhSliceArenaPositions(w,X,Y,G,L,d,W) ∧ GhSliceArenaEdges(w,Ar,Ops,W,Y,E) ∧
    GhSafetyCanonical(W,Y,E,R) ∧ GhSliceCanonicalMoves(W,Y,E,R,T)⟫

include Z in
theorem gh_slice_atlas_pack_unique {p W E R T W' E' R' T' : M.Domain}
    (h : GhSliceAtlasPack (M:=M) p W E R T) (g : GhSliceAtlasPack (M:=M) p W' E' R' T') :
    W=W' ∧ E=E' ∧ R=R' ∧ T=T' := by
  obtain ⟨u,v,pW,uE,vR⟩ := h
  obtain ⟨u',v',pW',uE',vR'⟩ := g
  obtain ⟨rfl,rfl⟩ := J.injective pW pW'
  obtain ⟨rfl,rfl⟩ := J.injective uE uE'
  obtain ⟨rfl,rfl⟩ := J.injective vR vR'
  exact ⟨rfl,rfl,rfl,rfl⟩

include Z in
theorem gh_slice_atlas_exists {w X G L Ar Ops D YSpace V : M.Domain}
    (vf : Fn0_d D YSpace V)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (ne : ∀ d Y, Rd_entry_d d Y V → ∃ a, M.mem a Y) :
    ∃ A, M.IsSetFunction J A ∧ ∀ d, M.mem d D →
      ∃ p, Rd_entry_d d p A ∧ GhSliceAtlasRow Z w X G L Ar Ops V d p := by
  obtainₛ _P,_pr,A,af,read := ⟪d ∈ D ↦ p | GhSliceAtlasRow(w,X,G,L,Ar,Ops,V,d,p)⟫ using J
  case total =>
    intro d dd
    obtain ⟨Y,_,dY⟩ := vf.2.1 d dd
    obtain ⟨W,positions⟩ := gh_slice_arena_positions_exists Z w X Y G L d
    obtain ⟨E,edges⟩ := gh_slice_arena_edges_exists Z w Ar Ops W Y
    obtain ⟨S⟩ := gh_safety_solution Z W E (ord d Y dY) (ne d Y dY)
    obtain ⟨R,r⟩ := gh_safety_canonical_exists Z S
    obtain ⟨T,t⟩ := gh_slice_canonical_moves_exists Z (ord d Y dY) (ne d Y dY) S r
    obtain ⟨v,vRT⟩ := J.total R T
    obtain ⟨u,uEv⟩ := J.total E v
    obtain ⟨p,pWu⟩ := J.total W u
    exact ⟨p,Y,W,E,R,T,dY,⟨u,v,pWu,uEv,vRT⟩,positions,edges,r,t⟩
  case unique =>
    rintro d _ p p' ⟨Y,W,E,R,T,dY,pa,wp,ep,r,t⟩ ⟨Y',W',E',R',T',dY',pa',wp',ep',r',t'⟩
    have eY := (fn0_function_l K vf).1.2 d Y Y' dY dY'
    subst Y'
    have eW := gh_slice_arena_positions_unique Z wp wp'
    subst W'
    have eE := gh_slice_arena_edges_unique Z ep ep'
    subst E'
    have eR := gh_safety_canonical_unique Z r r'
    subst R'
    have eT := gh_slice_canonical_moves_unique Z (ord d Y dY) t t'
    subst T'
    obtain ⟨u,v,pW,uE,vR⟩ := pa
    obtain ⟨u',v',pW',uE',vR'⟩ := pa'
    have ev := J.unique vR vR'
    subst v'
    have eu := J.unique uE uE'
    subst u'
    exact J.unique pW pW'
  refine ⟨A,af.1,fun d dd => ?_⟩
  obtain ⟨p,_,dp⟩ := af.2.2 d dd
  exact ⟨p,dp,((read d p).mp dp).2⟩

variable (useRank : Bool) in
private set_predicate GhSliceAtlasProject / ghSliceAtlasProject_m (A d B) in M :=
  ⟪∃ p W E R T, rd_entry0_sat_l(d,p,A) ∧ GhSliceAtlasPack(p,W,E,R,T) ∧
    (if useRank then Formula.satisfies_extensionalEq_iff_eq(B,R)
      else Formula.satisfies_extensionalEq_iff_eq(B,T))⟫

include Z in
private theorem gh_slice_atlas_project (b : Bool) {w X G L Ar Ops D V A : M.Domain}
    (af : M.IsSetFunction J A) (all : ∀ d, M.mem d D →
      ∃ p, Rd_entry_d d p A ∧ GhSliceAtlasRow Z w X G L Ar Ops V d p) :
    ∃ B, M.IsSetFunction J B ∧ ∀ d R, Rd_entry_d d R B ↔ M.mem d D ∧ GhSliceAtlasProject (M:=M) b A d R := by
  obtainₛ _Y,_yr,B,bf,read := ⟪d ∈ D ↦ R | GhSliceAtlasProject[b] (A,d,R)⟫ using J
  case total =>
    intro d dd
    obtain ⟨p,dp,Y,W,E,R,T,dY,pack,positions,edges,r,t⟩ := all d dd
    cases b
    · exact ⟨T,p,W,E,R,T,dp,pack,rfl⟩
    · exact ⟨R,p,W,E,R,T,dp,pack,rfl⟩
  case unique =>
    rintro d _ U V' ⟨p,W,E,R,T,dp,pack,e⟩ ⟨q,W',E',R',T',dq,pack',e'⟩
    have eq := af.2 d p q dp dq
    subst q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_slice_atlas_pack_unique Z pack pack'
    cases b
    · exact e.trans e'.symm
    · exact e.trans e'.symm
  exact ⟨B,bf.1,read⟩

structure GhSliceAtlasCharts (w X G L Ar Ops D V R T : M.Domain) : Prop where
  rankChart : M.IsSetFunction J R
  moveChart : M.IsSetFunction J T
  moveFunction : ∀ d T', Rd_entry_d d T' T → M.IsSetFunction J T'
  rankFunction : ∀ d R', Rd_entry_d d R' R → M.IsSetFunction J R'
  rankOrdinal : ∀ d R', Rd_entry_d d R' R → ∀ h i, Rd_entry_d h i R' → M.IsOrdinal i
  row : ∀ d, M.mem d D → ∃ Y W E R' T', Rd_entry_d d Y V ∧
    Rd_entry_d d R' R ∧ Rd_entry_d d T' T ∧
    GhSliceArenaPositions Z w X Y G L d W ∧ GhSliceArenaEdges (M:=M) w Ar Ops W Y E ∧
    GhSafetyCanonical (M:=M) W Y E R' ∧ GhSliceCanonicalMoves (M:=M) W Y E R' T'

theorem gh_slice_atlas_charts_exists {w X G L Ar Ops D YSpace V : M.Domain}
    (vf : Fn0_d D YSpace V)
    (ord : ∀ d Y, Rd_entry_d d Y V → M.IsOrdinal Y)
    (ne : ∀ d Y, Rd_entry_d d Y V → ∃ a, M.mem a Y) :
    ∃ R T, GhSliceAtlasCharts Z w X G L Ar Ops D V R T := by
  obtain ⟨A,af,at'⟩ := gh_slice_atlas_exists Z (w:=w) (X:=X) (G:=G) (L:=L) (Ar:=Ar) (Ops:=Ops) vf ord ne
  obtain ⟨R,rf,rr⟩ := gh_slice_atlas_project Z true af at'
  obtain ⟨T,tf,tr⟩ := gh_slice_atlas_project Z false af at'
  have rows d (dd : M.mem d D) : ∃ Y W E R' T', Rd_entry_d d Y V ∧
      Rd_entry_d d R' R ∧ Rd_entry_d d T' T ∧
      GhSliceArenaPositions Z w X Y G L d W ∧ GhSliceArenaEdges (M:=M) w Ar Ops W Y E ∧
      GhSafetyCanonical (M:=M) W Y E R' ∧ GhSliceCanonicalMoves (M:=M) W Y E R' T' := by
    obtain ⟨p,dp,Y,W,E,R',T',dY,pack,wp,ep,r,t⟩ := at' d dd
    exact ⟨Y,W,E,R',T',dY,(rr d R').mpr ⟨dd,p,W,E,R',T',dp,pack,rfl⟩,
      (tr d T').mpr ⟨dd,p,W,E,R',T',dp,pack,rfl⟩,wp,ep,r,t⟩
  refine ⟨R,T,rf,tf,?_,?_,?_,rows⟩
  · intro d t dt
    obtain ⟨_,_,_,_,t',_,_,dt',_,_,_,moves⟩ := rows d ((tr d t).mp dt).1
    exact ((tf.2 d t' t dt' dt) ▸ (fn0_function_l K moves.1).1)
  · intro d r dr
    obtain ⟨_,_,_,r',_,_,dr',_,_,_,canon,_⟩ := rows d ((rr d r).mp dr).1
    exact ((rf.2 d r' r dr' dr) ▸ gh_slice_canonical_rank_function Z canon)
  · intro d r dr h i hi
    obtain ⟨_,_,_,r',_,_,dr',_,_,_,canon,_⟩ := rows d ((rr d r).mp dr).1
    have eq := rf.2 d r r' dr dr'
    exact gh_safety_rank_at_ord ((gh_safety_canonical_entry Z canon).mp (eq ▸ hi)).1

include Z in
private theorem gh_slice_relation_range (R : M.Domain) :
    ∃ P, ∀ y, M.mem y P ↔ ∃ x, Rd_entry_d x y R := by
  obtainₛ U,uu := ⟪⋃R⟫
  obtainₛ V,vu := ⟪⋃U⟫
  obtainₛ P,pr := ⟪y ∈ V | ∃ x, rd_entry0_sat_l(x,y,R)⟫
  refine ⟨P,fun y => (pr y).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,p,⟨s,t,sx,xy,pair⟩,pp⟩
  exact ⟨(vu y).mpr ⟨t,(uu t).mpr ⟨p,pp,(pair t).mpr (.inr rfl)⟩,(xy y).mpr (.inr rfl)⟩,
    x,p,⟨s,t,sx,xy,pair⟩,pp⟩

include Z in
theorem gh_slice_rank_bound_exists {R : M.Domain}
    (ord : ∀ d r, Rd_entry_d d r R → ∀ h i, Rd_entry_d h i r → M.IsOrdinal i) :
    ∃ κ z, M.IsOrdinal κ ∧ M.mem z κ ∧
      ∀ d r, Rd_entry_d d r R → ∀ h i, Rd_entry_d h i r → M.mem i κ := by
  obtain ⟨P,pr⟩ := gh_slice_relation_range Z R
  obtainₛ A,ar := ⟪⋃P⟫
  obtain ⟨V,vr⟩ := gh_slice_relation_range Z A
  obtainₛ z,zu := ⟪⋃V⟫
  have oo := Structure.IsOrdinal.of_union K zu (fun i iv => by
    obtain ⟨h,p,ph,pa⟩ := (vr i).mp iv
    obtain ⟨r,rp,pr'⟩ := (ar p).mp pa
    obtain ⟨d,dr⟩ := (pr r).mp rp
    exact ord d r dr h i ⟨p,ph,pr'⟩)
  obtain ⟨κ,ok,succ⟩ := KP.ordinal_successor_l K oo
  refine ⟨κ,z,ok,succ.predecessor_mem,fun d r dr h i hi => ?_⟩
  obtain ⟨p,pi,ph⟩ := hi
  have iv := (vr i).mpr ⟨h,p,pi,(ar p).mpr ⟨r,(pr r).mpr ⟨d,dr⟩,ph⟩⟩
  rcases KP.ordinal_trichotomy_l K (ord d r dr h i ⟨p,pi,ph⟩) oo with eq|lt|gt
  · exact eq.symm ▸ succ.predecessor_mem
  · exact (succ i).mpr (.inl lt)
  · exact (KP.mem_irrefl_d K z ((zu z).mpr ⟨i,iv,gt⟩)).elim

#print axioms gh_slice_canonical_game
#print axioms gh_slice_atlas_exists
#print axioms gh_slice_atlas_charts_exists
#print axioms gh_slice_rank_bound_exists
end UltimateL.Intro.RankMarker
