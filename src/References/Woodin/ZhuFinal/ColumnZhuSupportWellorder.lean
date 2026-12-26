import ColumnZhuSupportRank
import ColumnWellorderedCountable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000
set_predicate ZhuSupportIn / zhuSupportIn_m (A x B α) in M using Z,Z.1,K :=
  ⟪∃y∈B,∃q,ZhuRankAt(A,x,y,α,q)⟫
set_predicate ZhuCodeIn / zhuCodeIn_m (A x B α q) in M using Z,Z.1,K :=
  ⟪∃y∈B,ZhuRankAt(A,x,y,α,q)⟫

include Z in
theorem zhu_min_rank_in_set {A x B α q y:M.Domain}
    (hy:M.mem y B) (h:ZhuRankAt Z A x y α q):
    ∃a r z,M.mem z B∧ZhuRankAt Z A x z a r∧
      ∀β t u,M.mem u B→ZhuRankAt Z A x u β t→
        (¬M.mem β a)∧(β=a→¬M.mem t r):=by
  let φ:UnarySchema 3:=⟨closedₛ zhuSupportIn_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ:Env M 3:=⟨fun i=>[A,x,B].get i,fun _=>A⟩
  have read i:φ.denote ρ i↔ZhuSupportIn Z A x B i:=by
    simp only [φ,ρ,schema_eval,zhuSupportIn_sat_l Z];rfl
  obtain ⟨a,_,ha,ma⟩:=ZF.ordinal_min_l Z φ ρ (zhu_rank_ord Z h).1 ((read α).mpr ⟨y,hy,q,h⟩)
  obtain ⟨v,vB,t,ht⟩:=(read a).mp ha
  let ψ:UnarySchema 4:=⟨closedₛ zhuCodeIn_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let τ:Env M 4:=⟨fun i=>[A,x,B,a].get i,fun _=>A⟩
  have rd i:ψ.denote τ i↔ZhuCodeIn Z A x B a i:=by
    simp only [ψ,τ,schema_eval,zhuCodeIn_sat_l Z];rfl
  obtain ⟨r,_,hr,mr⟩:=ZF.ordinal_min_l Z ψ τ (zhu_rank_ord Z ht).2 ((rd t).mpr ⟨v,vB,ht⟩)
  obtain ⟨z,zB,hz⟩:=(rd r).mp hr
  exact ⟨a,r,z,zB,hz,fun β t u uB hu=>⟨fun ba=>ma β ba ((read β).mpr ⟨u,uB,t,hu⟩),
    fun eq tr=>mr t tr ((rd t).mpr ⟨u,uB,eq ▸ hu⟩)⟩⟩

include Z in
theorem zhu_support_order {w R κ A x U:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (wk:M.mem w κ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ) (xr:M.mem x R) (seed:Seed (M:=M) A x U):
    ∃C L,M.IsSetCodedWellOrder J L C∧M.CardinalLessOrEqual J C w∧
      (∀y,M.mem y C↔M.mem y R∧La_d U y)∧
      (∀y z,Rd_entry_d y z L↔M.mem y C∧M.mem z C∧ZhuBefore Z A x y z):=by
  obtainₛ C,cr:=⟪y∈R | ZhuNamed(A,x,y)⟫
  have rd y:M.mem y C↔M.mem y R∧La_d U y:=(cr y).trans (and_congr_right fun _=>zhu_named_exact Z seed)
  obtainₛ L,rel,lr:=⟪y,z∈C | ZhuBefore(A,x,y,z)⟫ using J
  have labels y (yc:M.mem y C):∃α q,M.mem α κ∧ZhuRankAt Z A x y α q:=
    zhu_rank_exists Z real.1 wk reg sub (fn0_of_function_l K ((real.2 _).mp xr))
      (fn0_of_function_l K ((real.2 _).mp ((rd y).mp yc).1)) seed ((rd y).mp yc).2
  have before y z (yc:M.mem y C) (zc:M.mem z C) α q β r
      (h:ZhuRankAt Z A x y α q)(g:ZhuRankAt Z A x z β r):
      Rd_entry_d y z L↔M.mem α β∨(α=β∧M.mem q r):=
    (lr y z).trans ((and_iff_right yc).trans ((and_iff_right zc).trans (zhu_rank_compare Z h g)))
  have cmp {α q β r y z:M.Domain} (h:ZhuRankAt Z A x y α q)(g:ZhuRankAt Z A x z β r):
      (y=z)∨(M.mem α β∨α=β∧M.mem q r)∨(M.mem β α∨β=α∧M.mem r q):=by
    rcases KP.ordinal_trichotomy_l K (zhu_rank_ord Z h).1 (zhu_rank_ord Z g).1 with eq|lt|gt
    · subst β
      rcases KP.ordinal_trichotomy_l K (zhu_rank_ord Z h).2 (zhu_rank_ord Z g).2 with eq|lt|gt
      · subst r
        exact .inl (zhu_rank_inj Z h g)
      · exact .inr (.inl (.inr ⟨rfl,lt⟩))
      · exact .inr (.inr (.inr ⟨rfl,gt⟩))
    · exact .inr (.inl (.inl lt))
    · exact .inr (.inr (.inl gt))
  have wo:M.IsSetCodedWellOrder J L C:=by
    refine ⟨⟨rel.1,⟨?_,?_⟩,?_⟩,?_⟩
    · intro y yc yy
      obtain ⟨α,q,_,h⟩:=labels y yc
      exact ((before y y yc yc α q α q h h).mp yy).elim
        (KP.mem_irrefl_d K α) (fun h=>KP.mem_irrefl_d K q h.2)
    · intro y yc z zc v vc yz zv
      obtain ⟨α,q,_,h⟩:=labels y yc
      obtain ⟨β,r,_,g⟩:=labels z zc
      obtain ⟨γ,t,_,f⟩:=labels v vc
      have a:=(before y z yc zc α q β r h g).mp yz
      have b:=(before z v zc vc β r γ t g f).mp zv
      apply (before y v yc vc α q γ t h f).mpr
      rcases a with a|⟨eq,a⟩ <;> rcases b with b|⟨eq',b⟩
      · exact .inl ((zhu_rank_ord Z f).1.transitive β b α a)
      · exact .inl (eq' ▸ a)
      · exact .inl (eq.symm ▸ b)
      · exact .inr ⟨eq.trans eq',(zhu_rank_ord Z f).2.transitive r b q a⟩
    · intro y yc z zc
      obtain ⟨α,q,_,h⟩:=labels y yc
      obtain ⟨β,r,_,g⟩:=labels z zc
      rcases cmp h g with eq|lt|gt
      · obtain rfl:=eq
        exact .inl (fun _=>Iff.rfl)
      · exact .inr (.inl ((before y z yc zc α q β r h g).mpr lt))
      · exact .inr (.inr ((before z y zc yc β r α q g h).mpr gt))
    · intro B bc ne
      obtain ⟨y,yb⟩:=ne
      obtain ⟨α,q,_,h⟩:=labels y (bc y yb)
      obtain ⟨a,r,z,zb,g,min⟩:=zhu_min_rank_in_set Z yb h
      refine ⟨z,zb,?_⟩
      intro v vb
      obtain ⟨β,t,_,f⟩:=labels v (bc v vb)
      rcases cmp g f with eq|lt|gt
      · obtain rfl:=eq
        exact .inl (fun _=>Iff.rfl)
      · exact .inr ((before z v (bc z zb) (bc v vb) a r β t g f).mpr lt)
      · exact (gt.elim (min β t v vb f).1 (fun ⟨eq,h⟩=>(min β t v vb f).2 eq h)).elim
  have xc:M.mem x C:=(rd x).mpr ⟨xr,seed.contains_right Z⟩
  obtain ⟨δ,otp,_⟩:=ZF.wellOrderType_existsUnique Z J wo
  have od:=otp.isOrdinal Z J wo
  obtain ⟨g,gb⟩:=(otp.equinumerous Z J wo).symm Z J
  have cc:=ordinal_enumerated_real_set_countable Z real ad dc (fun y yc=>((rd y).mp yc).1) od gb.1.1 gb.2 xc
  obtain ⟨h,hf,ho⟩:=cc
  obtain ⟨k,kc,_⟩:=ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (real.1.isOrdinal K) (fn0_function_l K hf) ho
  exact ⟨C,L,wo,⟨k,kc⟩,rd,lr⟩
#print axioms zhu_min_rank_in_set
#print axioms zhu_support_order
end UltimateL.RouteCol
