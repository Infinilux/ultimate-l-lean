import ColumnReadyNormMap
import UltimateL_WoodinSteelOrdinalCut
import UltimateL_WoodinGHMinimum
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000

theorem vp_ready_signed_rank_surj {w R A S U β P γ rank B b : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w P)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (bU : M.mem B U)
    {Q : M.Domain} (rw : RankedWadge w R Q γ rank)
    (brk : Rd_entry_d B b rank) (bβ : M.mem b β) :
    ∃ a f,M.SuccessorOf a b∧ M.mem f U ∧ M.IsSetFunctionFromTo I f R a ∧ M.IsSetSurjectiveOnto I f R a := by
  have trU := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨T,C,E,tU,cU,_,table⟩ := gh_ready_signed_table Z real seed trU sU ready bU
  obtain ⟨pow,og,rf,ro,cmp⟩ := rw
  let fr := fn0_function_l K rf
  have bp := fr.input_mem_of_pairMember brk
  have bR := (pow B).mp bp
  have bg := fr.output_mem_of_pairMember brk
  obtain ⟨a,suc⟩ := KP.exists_successor K b
  have oa := KP.successor_isOrdinal K (og.mem bg) suc
  have aβ := gh_native_jensen_index_below Z lim bβ suc
  have row c (cr : M.mem c R) : ∃ X,M.mem X Q∧GhRowRead (M:=M) R T c X := by
    obtainₛ X,law := ⟪y∈R|rd_entry0_sat_l(c,y,T)⟫
    exact ⟨X,(pow X).mpr fun y h=>((law y).mp h).1,fun y yr=>((law y).trans (and_iff_right yr)).symm⟩
  have bound X (xQ : M.mem X Q) c (cr:M.mem c R) (read : GhRowRead (M:=M) R T c X)
      i (ir : Rd_entry_d X i rank) : M.mem i a := by
    have ig := fr.output_mem_of_pairMember ir
    rcases KP.ordinal_trichotomy_l K (og.mem ig) (og.mem bg) with rfl|ib|bi
    · exact (suc i).mpr (.inr (fun _=>Iff.rfl))
    · exact (suc i).mpr (.inl ib)
    · have lt := (cmp B bp X xQ b bg i ig brk ir).mpr bi
      exact False.elim ((gh_not_reverse_of_wadge_strict Z real finite ((pow X).mp xQ) lt)
        ((gh_signed_iff_either_reduces Z real finite ((pow X).mp xQ)).mpr ((table.1 X).mp ⟨c,cr,read⟩)))
  obtainₛ (point) f,ff,read := ⟪c∈R↦i∈a|∃X∈Q,(∀y∈R,rd_entry0_sat_l(c,y,T)↔y∈X)∧rd_entry0_sat_l(X,i,rank)⟫ using I
  case value =>
    intro c cr
    obtain ⟨X,xQ,cX⟩ := row c cr
    obtain ⟨i,ig,xi⟩ := fr.2.2 X xQ
    refine ⟨i,bound X xQ c cr cX i xi,⟨X,xQ,cX,xi⟩,?_⟩
    rintro j ⟨Y,yQ,cY,yj⟩
    have e : X=Y := Z.1.eq_of_same_members X Y fun y=>⟨
      fun h=>(cY y ((pow X).mp xQ y h)).mp ((cX y ((pow X).mp xQ y h)).mpr h),
      fun h=>(cX y ((pow Y).mp yQ y h)).mp ((cY y ((pow Y).mp yQ y h)).mpr h)⟩
    exact fr.1.2 _ _ _ xi (e.symm ▸ yj)
  have onto : M.IsSetSurjectiveOnto I f R a := by
    intro i ia
    have get (X : M.Domain) (xQ : M.mem X Q) (xi : Rd_entry_d X i rank)
        (red : EitherReduces (M:=M) w R X B) : ∃c,M.mem c R∧Rd_entry_d c i f := by
      obtain ⟨c,cr,cX⟩ := (table.1 X).mpr red
      exact ⟨c,cr,(read c i).mpr ⟨cr,X,xQ,cX,xi⟩⟩
    rcases (suc i).mp ia with ib|eq
    · have ig := og.transitive b bg i ib
      obtain ⟨X,xQ,xi⟩ := ro i ig
      exact get X xQ xi (.inl ((cmp X xQ B bp i ig b bg xi brk).mpr ib).1)
    · have e := Z.1.eq_of_same_members i b eq
      exact get B bp (e.symm ▸ brk) (.inl (reduces_refl Z real))
  have comp x y i j (xi : Rd_entry_d x i f) (yj : Rd_entry_d y j f) :
      Rd_entry_d x y C ↔ M.mem i j := by
    obtain ⟨xr,X,xQ,cX,xi'⟩ := (read x i).mp xi
    obtain ⟨yr,Y,yQ,cY,yj'⟩ := (read y j).mp yj
    exact ((table.2 x y X Y xr yr cX cY).1).trans
      (cmp X xQ Y yQ i (fr.output_mem_of_pairMember xi') j (fr.output_mem_of_pairMember yj') xi' yj')
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed trU sU ready
  exact ⟨a,f,suc,vp_norm_map_in_ready Z seed.transitive lim lev sU ready rU cU aβ ff onto comp,ff,onto⟩

#print axioms vp_ready_signed_rank_surj
end UltimateL.RouteCol
