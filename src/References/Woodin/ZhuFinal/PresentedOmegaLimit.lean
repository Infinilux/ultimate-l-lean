import PresentedCountableContinuity
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

theorem presented_omega_norm {w R θ:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ):
    GhPresentedNorm Z w R θ w := by
  obtain ⟨z,_,zw⟩:=real.1.1.1
  obtainₛ (point) F,ff,fr:=⟪x∈R ↦ i∈w | rd_entry0_sat_l(z,i,x)⟫ using J
  case value =>
    intro x xr
    have xf:=fn0_of_function_l K ((real.2 x).mp xr)
    obtain ⟨i,iw,zi⟩:=xf.2.1 z zw
    exact ⟨i,iw,zi,fun j zj=>(fn0_function_l K xf).1.2 z i j zi zj⟩
  have fo:M.IsSetSurjectiveOnto J F R w:=by
    intro i iw
    obtain ⟨x,xf,law⟩:=fn0_constant_l K (A:=w) iw
    have xr:=(real.2 x).mpr (fn0_function_l K xf)
    exact ⟨x,xr,(fr x i).mpr ⟨xr,(law z i).mpr ⟨zw,rfl⟩⟩⟩
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  obtain ⟨d,digit⟩:=gh_digit_read (M:=M) zw
  have top:=gh_pc_unconditional_top Z real ad dc th
  obtain ⟨Y,yp,yr⟩:=gh_pc_less Z real ad dc th zw top digit co.1 co.2.1
  refine ⟨F,Y,ff,fo,yp,?_⟩
  intro t tr x xr y yr' sp
  have tf:=fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 (spl t tf) sp
  have xf:=co.1.2.2 t tf
  have yf:=co.2.1.2.2 t tf
  have xi:Rd_entry_d (l t) (d (l t)) F:=(fr _ _).mpr ⟨xr,digit _ xf⟩
  have yj:Rd_entry_d (r t) (d (r t)) F:=(fr _ _).mpr ⟨yr',digit _ yf⟩
  exact (yr t tf).trans ⟨fun h=>⟨_,ff.output_mem_of_pairMember xi,xi,_,ff.output_mem_of_pairMember yj,yj,h⟩,
    fun ⟨i,_,hi,j,_,hj,h⟩=>by
      change M.mem (d (l t)) (d (r t))
      exact ff.1.2 _ _ _ hi xi ▸ ff.1.2 _ _ _ hj yj ▸ h⟩

theorem presented_first_large {w R θ δ:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (oδ:M.IsOrdinal δ) (ne:∃ a,M.mem a δ) (norm:GhPresentedNorm Z w R θ δ):
    ∃ c,M.IsCardinal J c∧M.mem δ c∧M.mem w c∧M.mem c θ∧GhPresentedNorm Z w R θ c := by
  rcases KP.ordinal_trichotomy_l K oδ (real.1.isOrdinal K) with eq|lt|gt
  · obtain ⟨c,ha,dc',ct,cp⟩:=presented_hartogs_successor Z real ad dc th oδ ne norm
    exact ⟨c,ha.isCardinal Z J,dc',eq ▸ dc',ct,cp⟩
  · obtain ⟨z,_,zw⟩:=real.1.1.1
    obtain ⟨c,ha,wc,ct,cp⟩:=presented_hartogs_successor Z real ad dc th
      (real.1.isOrdinal K) ⟨z,zw⟩ (presented_omega_norm Z real ad dc th)
    exact ⟨c,ha.isCardinal Z J,ha.1.transitive w wc δ lt,wc,ct,cp⟩
  · obtain ⟨c,ha,dc',ct,cp⟩:=presented_hartogs_successor Z real ad dc th oδ ne norm
    exact ⟨c,ha.isCardinal Z J,dc',ha.1.transitive δ dc' w gt,ct,cp⟩

/-- Every genuinely presented nonzero ordinal has an actual presented
uncountable limit cardinal above it. The countable increasing cardinal
sequence is an internal DC chain, not a host sequence of ordinals. -/
theorem presented_limit_above {w R θ δ:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (oδ:M.IsOrdinal δ) (ne:∃ a,M.mem a δ) (norm:GhPresentedNorm Z w R θ δ):
    ∃ ξ,M.IsLimitCardinal J ξ∧M.mem w ξ∧M.mem δ ξ∧M.mem ξ θ∧GhPresentedNorm Z w R θ ξ := by
  obtain ⟨c,cc,dc',wc,ct,cp⟩:=presented_first_large Z real ad dc th oδ ne norm
  obtainₛ D,dr:=⟪η∈θ | Formula.satisfies_isCardinal_iff(η)∧w∈η∧GhPresentedNorm(w,R,θ,η)⟫ using J
  obtainₛ G,_rel,gr:=⟪i, j ∈ D | i∈j⟫ using J
  have serial a (aD:M.mem a D):∃ b,M.mem b D∧Rd_entry_d a b G:=by
    obtain ⟨_,ac,wa,ap⟩:=(dr a).mp aD
    obtain ⟨b,ha,ab,bt,bp⟩:=presented_hartogs_successor Z real ad dc th ac.1 ⟨w,wa⟩ ap
    have bd:=(dr b).mpr ⟨bt,ha.isCardinal Z J,ha.1.transitive a ab w wa,bp⟩
    exact ⟨b,bd,(gr a b).mpr ⟨aD,bd,ab⟩⟩
  obtain ⟨S,sf,zero,step⟩:=dc D G c ((dr c).mpr ⟨ct,cc,wc,cp⟩) serial
  obtain ⟨E,er⟩:=ZF.exists_range_of_setFunction Z J sf.1 sf.2.1
  obtainₛ ξ,un:=⟪⋃E⟫
  have inD a (aE:M.mem a E):M.mem a D:=by
    obtain ⟨i,ia⟩:=(er a).mp aE
    exact sf.output_mem_of_pairMember ia
  have oξ:M.IsOrdinal ξ:=Structure.IsOrdinal.of_union K un
    (fun a ae=>((dr a).mp (inD a ae)).2.1.1)
  have larger i a (ia:Rd_entry_d i a S):∃ j b,Rd_entry_d j b S∧M.mem a b:=by
    obtain ⟨j,js,jw⟩:=real.1.1.2 i (sf.input_mem_of_pairMember ia)
    obtain ⟨b,_,jb⟩:=sf.2.2 j jw
    exact ⟨j,b,jb,((gr a b).mp (step i j a b js ia jb)).2.2⟩
  have below i a (ia:Rd_entry_d i a S):M.mem a ξ:=by
    obtain ⟨j,b,jb,ab⟩:=larger i a ia
    exact (un a).mpr ⟨b,(er b).mpr ⟨j,jb⟩,ab⟩
  have wide a (ax:M.mem a ξ):∃ b,M.mem b ξ∧M.IsCardinal J b∧M.mem a b:=by
    obtain ⟨b,bE,ab⟩:=(un a).mp ax
    obtain ⟨i,ib⟩:=(er b).mp bE
    exact ⟨b,below i b ib,((dr b).mp (sf.output_mem_of_pairMember ib)).2.1,ab⟩
  have cardξ:M.IsCardinal J ξ:=by
    refine ⟨oξ,?_⟩
    intro a ax eq
    obtain ⟨b,bx,bc,ab⟩:=wide a ax
    obtain ⟨f,fi⟩:=eq.symm Z J
    obtain ⟨g,gi⟩:=ZF.exists_inclusionInjection Z J (oξ.transitive.memberSubset bx)
    have ba:M.CardinalLessOrEqual J b a:=ZF.exists_compositionInjection Z J gi fi.1
    have aSub:=bc.1.transitive.memberSubset ab
    obtain ⟨h,hi⟩:=ZF.exists_inclusionInjection Z J aSub
    have eq':M.Equinumerous J a b:=by
      exact ZF.equinumerous_of_cardinalLessOrEqual Z J ⟨h,hi⟩ ba
    exact bc.2 a ab eq'
  obtain ⟨z,ze,_⟩:=real.1.1.1
  have zc:=zero z ze
  have cξ:=below z c zc
  have wξ:=oξ.transitive c cξ w wc
  have δξ:=oξ.transitive c cξ δ dc'
  have sf':M.IsSetFunctionFromTo J S w ξ:=⟨sf.1,sf.2.1,fun i iw=>by
    obtain ⟨a,_,ia⟩:=sf.2.2 i iw
    exact ⟨a,below i a ia,ia⟩⟩
  have np:=presented_countable_cofinal Z real ad dc th oξ ⟨w,wξ⟩ sf'
    (fun a ax=>by
      obtain ⟨b,bE,ab⟩:=(un a).mp ax
      obtain ⟨i,ib⟩:=(er b).mp bE
      exact ⟨i,b,sf.input_mem_of_pairMember ib,ib,ab⟩)
    (fun i a ia=>((dr a).mp (sf.output_mem_of_pairMember ia)).2.2.2)
  have low:M.mem ξ θ:=by
    obtain ⟨F,Y,ff,fo,yp,yr⟩:=np
    exact surjected_ordinal_below_theta Z th oξ ff fo
  exact ⟨ξ,⟨cardξ,wide⟩,wξ,δξ,low,np⟩

#print axioms presented_omega_norm
#print axioms presented_limit_above
end UltimateL.RouteUniform
