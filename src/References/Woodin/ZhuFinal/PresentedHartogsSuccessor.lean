import PresentedHartogsCompare
import UltimateL_WoodinGHPresentedNorm
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2300000
attribute [local irreducible] hartogsLessCode

theorem hartogs_value_literal {w R η X L z p a x y D E:M.Domain}
    (real:Baire_d J w R) (lf:M.IsSetFunction J L)
    (sp:GhSplit Z w p x y) (xD:Rd_entry_d x D L) (yE:Rd_entry_d y E L)
    (value:HartogsCodeValue Z w R η X L z p a) :
    WellCodeType Z η X D E a∨(a=z∧¬WellCodeRaw η X D E) := by
  obtain ⟨u,ur,v,vr,sp',D',E',uD,vE,va⟩:=value
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp sp'
  obtain rfl:=lf.2 _ _ _ xD uD
  obtain rfl:=lf.2 _ _ _ yE vE
  exact va

/-- Actual strict-comparison pointclass on pairs of coded wellorders. -/
theorem hartogs_rank_pc {w R θ η F P X L h z G:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (ord:M.IsOrdinal η) (fn:M.IsSetFunctionFromTo J F R η) (onto:M.IsSetSurjectiveOnto J F R η)
    (cmp:GhBinaryTest Z w R θ (GhRankLt (M:=M) η F))
    (prod:M.IsCartesianProduct J P η η) (pow:M.IsPowerSetOf X P)
    (lf:M.IsSetFunctionFromTo J L R X) (lo:M.IsSetSurjectiveOnto J L R X)
    (bit:VpTernaryTest Z w R θ (VpRelBit (M:=M) F L))
    (gf:M.IsSetFunctionFromTo J G R h) (ze:∀ x,¬M.mem x z)
    (read:∀ p a,Rd_entry_d p a G↔M.mem p R∧HartogsCodeValue Z w R η X L z p a)
    {l r:M.Domain→M.Domain} (coord:GhCoordinates (M:=M) w l r)
    (spl:∀ t,Fn0_d w w t→GhSplit Z w t (l t) (r t)) :
    GhPointclass Z w R θ (fun t=>GhRankLt (M:=M) h G (l t) (r t)) := by
  let env (t:M.Domain):Fin 4→M.Domain:=fun i=>[l (l t),r (l t),l (r t),r (r t)].get i
  have names:GhVariables (M:=M) w env :=
    Fin.cases (gh_real_comp Z real coord.1 coord.1)
      (Fin.cases (gh_real_comp Z real coord.2.1 coord.1)
       (Fin.cases (gh_real_comp Z real coord.1 coord.2.1)
        (Fin.cases (gh_real_comp Z real coord.2.1 coord.2.1) (fun i=>i.elim0))))
  have test:=vp_small_real_pointclass Z real ad dc th
    (vp_rank_eq_test Z real ad dc th ord fn cmp) bit hartogsLessCode
    (fun _=>Fin.elim0) env (fun i=>i.elim0) names
  apply gh_pc_congr Z test
  intro t tf
  have pF:=coord.1.2.2 t tf
  have qF:=coord.2.1.2.2 t tf
  have pr:M.mem (l t) R:=(real.2 _).mpr (fn0_function_l K pF)
  have qr:M.mem (r t) R:=(real.2 _).mpr (fn0_function_l K qF)
  have lr x (xf:Fn0_d w w x):M.mem (l x) R:=(real.2 _).mpr (fn0_function_l K (coord.1.2.2 x xf))
  have rr x (xf:Fn0_d w w x):M.mem (r x) R:=(real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 x xf))
  obtain ⟨D,dx,pD⟩:=lf.2.2 _ (lr _ pF)
  obtain ⟨E,ex,pE⟩:=lf.2.2 _ (rr _ pF)
  obtain ⟨C,cx,qC⟩:=lf.2.2 _ (lr _ qF)
  obtain ⟨H,hx,qH⟩:=lf.2.2 _ (rr _ qF)
  obtain ⟨a,ah,pa⟩:=gf.2.2 _ pr
  obtain ⟨b,bh,qb⟩:=gf.2.2 _ qr
  have aRead:=hartogs_value_literal Z real lf.1 (spl (l t) pF) pD pE ((read _ _).mp pa).2
  have bRead:=hartogs_value_literal Z real lf.1 (spl (r t) qF) qC qH ((read _ _).mp qb).2
  refine (vp_small_formula_read Z fn onto lf lo hartogsLessCode Fin.elim0 Fin.elim0
    (env t) (fun i=>[D,E,C,H].get i) (fun i=>i.elim0)
    (Fin.cases pD (Fin.cases pE (Fin.cases qC (Fin.cases qH (fun i=>i.elim0)))))).trans ?_
  exact (hartogsLessCode_read Z prod pow ex hx ze aRead bRead).trans
    ⟨fun ab=>⟨a,ah,pa,b,bh,qb,ab⟩,fun ⟨a',_,pa',b',_,qb',ab⟩=>
      gf.1.2 _ _ _ pa' pa ▸ gf.1.2 _ _ _ qb' qb ▸ ab⟩

/-- A genuine presented norm climbs to the actual Hartogs successor
of its ordinal length. This uses all actual wellorders of subsets,
not an asserted closure under ordinal games or a choice of
wellordered representatives. -/
theorem presented_hartogs_successor {w R θ η:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (ord:M.IsOrdinal η) (ne:∃ i,M.mem i η)
    (norm:GhPresentedNorm Z w R θ η) :
    ∃ h,M.IsHartogsNumber J h η∧M.mem η h∧M.mem h θ∧GhPresentedNorm Z w R θ h := by
  obtain ⟨F,C,fn,onto,cp,raw⟩:=norm
  obtain ⟨l,r,coord,spl⟩:=gh_coordinates_split Z real
  have cmp:GhBinaryTest Z w R θ (GhRankLt (M:=M) η F) := by
    apply gh_pc_binary Z real ad dc th coord
    exact ⟨C,cp,fun t tf=>raw t ((real.2 t).mpr (fn0_function_l K tf))
      (l t) ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 t tf)))
      (r t) ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 t tf))) (spl t tf)⟩
  obtain ⟨P,X,L,prod,pow,lf,lo,bit⟩:=vp_presented_universal_relations Z real ad dc th ord ne fn onto cmp
  obtain ⟨h,hart⟩:=ZF.exists_hartogsNumber Z J η
  obtain ⟨z,ze,zw⟩:=real.1.1.1
  obtain ⟨G,gf,go,read⟩:=hartogs_value_function Z real prod pow lf lo hart ze
  have eq:M.mem η h:=by
    obtain ⟨id,inj,_⟩:=ZF.exists_identityBijection Z J η
    exact (hart.2 η ord).mpr ⟨id,inj⟩
  have low:=surjected_ordinal_below_theta Z th hart.1 gf go
  obtain ⟨Y,pres,law⟩:=hartogs_rank_pc Z real ad dc th ord fn onto cmp prod pow lf lo bit gf ze read coord spl
  refine ⟨h,hart,eq,low,G,Y,gf,go,pres,?_⟩
  intro t tr p pr q qr sp
  have tf:=fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨eq,eq'⟩:=gh_split_eq Z real.1 (spl t tf) sp
  exact (law t tf).trans (eq ▸ eq' ▸ Iff.rfl)

#print axioms presented_hartogs_successor
end UltimateL.RouteUniform
