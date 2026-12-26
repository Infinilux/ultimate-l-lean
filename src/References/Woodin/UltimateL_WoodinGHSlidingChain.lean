import UltimateL_WoodinGHSlidingDC
import UltimateL_WoodinGHSlidingLevel
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

include Z in
set_option maxHeartbeats 780000 in
/-- Extend an actual old chart by a queried substructure on a proper
level strictly above the prescribed point of the internal ladder. -/
theorem gh_sliding_advance {Φ : Lr_family} {Init : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (cat : GhSlideCatalog U D Φ) (co : M.IsCofinalOrdinalSequence J L w β)
    (iw : M.mem i w) (initU : M.mem Init U) (fn : M.IsSetFunctionFromTo J Init R U)
    (s : ∃ r, Rd_entry_d r S Init) :
    ∃ F, GhSlideOn S U R β D L i F ∧ GhSlideKeep R Init F := by
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  obtain ⟨a,ab,B,jb,all⟩ := gh_support_finite Z lim up [S,Init] (by
    intro y h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun h => h.symm ▸ su) (fun h => h.symm ▸ initU))
  obtain ⟨d,db,id⟩ := co.isSetFunctionFromTo.2.2 i iw
  obtain ⟨b,bb,lt,dt,C,jc,tc,crud,_⟩ := gh_nested_larger Z lim seed.transitive ab db
  have inc := ja_mono_l S P₀ ((lim.1.mem bb).transitive a lt) jb.2 jc
  have sc := inc S (all S (by simp))
  have ac := inc Init (all Init (by simp))
  have cu := ja_mem_l S P₀ bb jc up.2
  have bu := ((ht b).mp bb).1
  have fnC : M.IsSetFunctionFromTo J Init R C := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro r rr
    obtain ⟨y,_,ry⟩ := fn.2.2 r rr
    refine ⟨y,?_,ry⟩
    obtain ⟨p,py,pi⟩ := ry
    obtain ⟨v,vp,yv⟩ := (kpair_union_l M py y).mpr (.inr rfl)
    exact tc v (tc p (tc Init ac p pi) v vp) y yv
  obtain ⟨H,F,hu,fu,sub,ff,onto,cl,keep⟩ := gh_sliding_level Z real idx seed ar up su ready
    bu cu ⟨lim.1.mem bb,jc⟩ sc ⟨d,dt⟩ crud initU fnC cat
  obtain ⟨r,rs⟩ := s
  refine ⟨F,⟨fu,d,db,b,bb,C,cu,H,hu,id,dt,jc,keep r S rs,sub,
      fn0_of_function_l K ff,?_,cl⟩,?_⟩
  · exact fun y yh => onto y yh
  · exact fun t _ y ty => onto y (keep t y ty)

include Z in
set_option maxHeartbeats 820000 in
/-- The entire chain exists in the ambient structure. Its individual
graphs, but not necessarily the whole chain, are elements of U. -/
theorem gh_sliding_chain {Φ : Lr_family} {Init : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (up : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (cat : GhSlideCatalog U D Φ) (co : M.IsCofinalOrdinalSequence J L w β)
    (e0 : ∀ x, ¬ M.mem x e) (ew : M.mem e w)
    (initU : M.mem Init U) (fn : M.IsSetFunctionFromTo J Init R U)
    (s : ∃ r, Rd_entry_d r S Init) :
    ∃ Q, M.IsSetFunctionFromTo J Q w U ∧
      (∀ i F, Rd_entry_d i F Q → GhSlideOn S U R β D L i F) ∧
      (∀ i j F G, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j G Q → GhSlideKeep R F G) ∧
      ∀ F, Rd_entry_d e F Q → GhSlideKeep R Init F := by
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  obtain ⟨F,onF,base⟩ := gh_sliding_advance Z real idx seed ar up su ready cat co ew initU fn s
  have advance i j G (_iw : M.mem i w) (jw : M.mem j w) (_succ : M.SuccessorOf j i)
      (act : GhSlideOn S U R β D L i G) :
      ∃ T, GhSlideOn S U R β D L j T ∧ GhSlideKeep R G T := by
    obtain ⟨gu,_,_,_,_,C,cu,H,_,_,_,_,sh,sub,gf,onto,_⟩ := act
    have gfun := fn0_function_l K gf
    obtain ⟨r,_,rs⟩ := onto S sh
    refine gh_sliding_advance Z real idx seed ar up su ready cat co jw gu ?_ ⟨r,rs⟩
    refine ⟨gfun.1,gfun.2.1,?_⟩
    intro t tr
    obtain ⟨y,yh,ty⟩ := gfun.2.2 t tr
    exact ⟨y,tu C cu y (sub y yh),ty⟩
  obtain ⟨Q,qf,ef,all,steps⟩ := gh_sliding_dc Z real.1 dc e0 ew onF advance
  refine ⟨Q,qf,all,steps,?_⟩
  intro G eg
  obtain rfl := qf.1.2 e _ _ ef eg
  exact base

#print axioms gh_sliding_advance
#print axioms gh_sliding_chain
end UltimateL.Intro.RankMarker
