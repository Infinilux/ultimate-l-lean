import UltimateL_WoodinGHUnionHartogs
import UltimateL_WoodinGHNormThetaZeroPayoff
import UltimateL_WoodinGHCardinalQuotientNorm
import UltimateL_WoodinGHSteelTrangParameterCarrier

/-! An original hard carrier cannot reach a Wadge gap below any presented
ordinal norm. This uses the actual packed comparison in the original real
pairing, and its bounded unpacking inside the same Jensen level U. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
private theorem norm_rank_code_pair_delta {n} (w f g a b c : Term n) :
    (ghCodePair_m w f g a b c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem norm_rank_unpack_delta {n} (w R f g D p : Term n) :
    (ghNormRankUnpack_m w R f g D p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (norm_rank_code_pair_delta ..))))

include Z in
set_option maxHeartbeats 2400000 in
theorem gh_sliding_hard_presented_length {w R I x f g E A S U β ζ θ η : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (ord : M.IsOrdinal η) (norm : GhPresentedNorm Z w R θ η) :
    M.mem η ζ := by
  obtain ⟨F,Y,fn,onto,pres,test⟩ := norm
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,pres,fun t tf => test t (rr tf) _ (rr (co.1.2.2 t tf))
      _ (rr (co.2.1.2.2 t tf)) (spl t tf)⟩
  obtain ⟨D,dp,law⟩ := gh_pc_paired_image Z real ad dc th co
    (gh_pc_unconditional_top Z real ad dc th) @cmp f g
  have lengths := (gh_sliding_hard_lengths Z real idx xr hard).1
  obtain ⟨dr,_,κ,_,_,ok,tree,_⟩ := gh_two_suslin_of_presented Z real ad dc th dp
  have du := hard.2.2.1 D κ dr ok tree
  have read c : M.mem c D ↔ M.mem c R ∧ GhNormRankPack (M:=M) w R f g η F c := by
    constructor
    · intro cd
      have cr := dr c cd
      exact ⟨cr,(law c (fn0_of_function_l K ((real.2 c).mp cr))).mp cd⟩
    · rintro ⟨cr,h⟩
      exact (law c (fn0_of_function_l K ((real.2 c).mp cr))).mpr h
  obtain ⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩ := hard.1
  have tr := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tr su ready
  have rr : M.mem R S := by
    obtain ⟨p,pa,ts,ps,_⟩ := seed
    exact ts p ps R ((pa R).mpr (.inr rfl))
  have ru := tr S su R rr
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have fre u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
  obtain ⟨B,bu,prod⟩ := gh_club_product Z rud ru ru
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghNormRankUnpack_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ norm_rank_unpack_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,f,g,D].get i,fun _ => w⟩
  obtain ⟨C,cu,rows⟩ := plain_jensen_limit_separation Z lim seed.transitive lev bu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases (tr R ru f fr) (Fin.cases (tr R ru g gr)
      (Fin.cases du (fun i => i.elim0))))))
  have entry p : M.mem p C ↔ M.mem p B ∧ GhNormRankUnpack (M:=M) w R f g D p := by
    rw [rows]
    simp only [φ,schema_read,ghNormRankUnpack_sat_l Z.1]
    rfl
  have cmp a b (ar : M.mem a R) (br : M.mem b R) :
      Rd_entry_d a b C ↔ GhRankLt (M:=M) η F a b := by
    constructor
    · rintro ⟨p,pa,pc⟩
      obtain ⟨_,u,ur,v,vr,c,cd,pp,code⟩ := (entry p).mp pc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pp pa
      obtain ⟨_,v',vr',z,zr,code',rank⟩ := (read c).mp cd
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fre u ur) (fre v vr) (fre v' vr') (fre z zr) code code'
      exact rank
    · intro rank
      obtain ⟨c,code⟩ := gh_codePair_exists Z real.1 idx (fre a ar) (fre b br)
      have cr := (real.2 c).mpr (fn0_function_l K code.1)
      have cd := (read c).mpr ⟨cr,a,ar,b,br,code,rank⟩
      obtain ⟨p,pa⟩ := J.total a b
      exact ⟨p,pa,(entry p).mpr ⟨(prod p).mpr ⟨a,ar,b,br,pa⟩,a,ar,b,br,c,cd,pa,code⟩⟩
  exact lengths η ⟨ord,F,C,fn,onto,cu,cmp⟩

include Z in
theorem gh_sliding_hard_not_below_omega_two {w R I x f g E A S U β ζ θ Ω Ω₂ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (one : M.IsHartogsNumber J Ω w) (two : M.IsHartogsNumber J Ω₂ Ω) :
    ¬ M.mem ζ Ω₂ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cf,_⟩ := hard.1
  obtain ⟨_,⟨nz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  intro below
  exact KP.mem_irrefl_d K ζ (gh_sliding_hard_presented_length Z real ad dc th idx xr hard
    nz.1 (gh_below_omega_two_presented_norm Z real ad dc th one two below nz.2.1))

#print axioms gh_sliding_hard_presented_length
#print axioms gh_sliding_hard_not_below_omega_two

include Z in
theorem gh_sliding_hard_presented_hartogs_length {w R I x f g E A S U β ζ θ κ η : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (inf : M.IsInfiniteCardinal J w κ) (norm : GhPresentedNorm Z w R θ κ)
    (hart : M.IsHartogsNumber J η κ) :
    M.mem η ζ := by
  obtain ⟨V,un⟩ := gh_parameter_universe Z real idx
  have ku := gh_union_of_norm Z real idx ad dc th un inf.1.1 norm
  have eu := gh_union_hartogs Z real idx ad dc th un inf ku hart
  have kn := (hart.2 κ inf.1.1).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  exact gh_sliding_hard_presented_length Z real ad dc th idx xr hard hart.1
    ((gh_union_norm_iff Z real idx ad dc th un hart.1 ⟨κ,kn⟩).mp eu)

include Z in
theorem gh_sliding_hard_above_omega_two {w R I x f g E A S U β ζ θ Ω Ω₂ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (one : M.IsHartogsNumber J Ω w) (two : M.IsHartogsNumber J Ω₂ Ω) :
    M.mem Ω₂ ζ := by
  have sk := UltimateL.CoveringInternal.hartogs_omega Z real.1 one
  have inf : M.IsInfiniteCardinal J w Ω := ⟨sk.1,ZF.exists_inclusionInjection Z J (sk.1.1.transitive.memberSubset sk.2.1)⟩
  exact gh_sliding_hard_presented_hartogs_length Z real ad dc th idx xr hard inf
    (gh_omega_one_presented_norm Z real ad dc th one) two

include Z in
theorem gh_sliding_hard_scs_height_bound {w R I x f g E A S U β ζ θ δ V : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (un : GhSCSUniverse Z w R f g V) (height : GhUnionHeight (M:=M) V δ) :
    M.MemberSubset δ ζ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cf,_⟩ := hard.1
  obtain ⟨_,⟨nz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  intro i id
  obtain ⟨iu,oi⟩ := (height i).mp id
  obtain ⟨j,oj,s⟩ := KP.ordinal_successor_l K oi
  have jz := gh_sliding_hard_presented_length Z real ad dc th idx xr hard oj
    (gh_union_successor_norm Z real idx ad dc th un oi s iu)
  exact nz.1.transitive j jz i s.predecessor_mem

#print axioms gh_sliding_hard_presented_hartogs_length
#print axioms gh_sliding_hard_above_omega_two
#print axioms gh_sliding_hard_scs_height_bound
end UltimateL.Intro.RankMarker