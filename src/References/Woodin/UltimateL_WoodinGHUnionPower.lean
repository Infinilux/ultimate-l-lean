import UltimateL_WoodinGHUnionPowerNames

/-! The actual internal power set of every ordinal below the height belongs to the union. Construct a common carrier for all subsets simultaneously by adjoining their named evaluation columns. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

theorem gh_union_eval_iff (gf : M.IsSetFunctionFromTo J G R κ)
    (lf : M.IsSetFunctionFromTo J L R X) (pa : Rd_entry_d p A L) (yi : Rd_entry_d y i G) :
    GhUnionEval (M:=M) G L p y ↔ M.mem i A := by
  constructor
  · rintro ⟨B,j,pb,yj,jb⟩
    obtain rfl := lf.1.2 _ _ _ pa pb
    obtain rfl := gf.1.2 _ _ _ yi yj
    exact jb
  exact fun h => ⟨A,i,pa,yi,h⟩

theorem gh_union_less_iff (gf : M.IsSetFunctionFromTo J G R κ)
    (xi : Rd_entry_d x i G) (yj : Rd_entry_d y j G) :
    GhRankLt (M:=M) κ G x y ↔ M.mem i j := by
  constructor
  · rintro ⟨u,_,xu,v,_,yv,uv⟩
    obtain rfl := gf.1.2 _ _ _ xi xu
    obtain rfl := gf.1.2 _ _ _ yj yv
    exact uv
  exact fun ij => ⟨i,gf.output_mem_of_pairMember xi,xi,j,gf.output_mem_of_pairMember yj,yj,ij⟩

include real idx ad dc th in
set_option maxHeartbeats 3300000 in
theorem gh_union_power_quotient (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ)
    (pow : M.IsPowerSetOf X κ) : GhSCSQuotient Z w R f g X := by
  classical
  obtain ⟨G,L,gf,go,lf,lo,cmp,eval⟩ := gh_union_power_names Z real ad dc th ok norm pow
  obtain ⟨P,_,wc,_⟩ := gh_parameter_graph Z real idx gf ok.transitive go
  let u k := if kr : M.mem k R then (lf.2.2 _ kr).choose else κ
  have hit k (kr : M.mem k R) : Rd_entry_d k (u k) L := by
    simp only [u,dite_eq_left kr]
    exact (lf.2.2 k kr).choose_spec.2
  have sub k (kr : M.mem k R) : M.MemberSubset (u k) κ :=
    (pow _).mp (lf.output_mem_of_pairMember (hit _ kr))
  have read k b i (kr : M.mem k R) (bi : Rd_entry_d b i G) :=
    gh_union_eval_iff Z gf lf (hit k kr) bi
  have edge a b i j (ai : Rd_entry_d a i G) (bj : Rd_entry_d b j G) :=
    gh_union_less_iff Z gf ai bj
  obtain ⟨V,q,law⟩ := gh_union_adjoin Z real idx ad dc th wc edge sub read @cmp @eval
  have eq : V = X := Z.1.eq_of_same_members _ _ fun A => by
    rw [law A,pow A]
    constructor
    · rintro (ak|⟨k,kr,rfl⟩)
      · exact ok.transitive.memberSubset ak
      exact sub k kr
    intro s
    obtain ⟨k,kr,ka⟩ := lo A ((pow A).mpr s)
    exact .inr ⟨k,kr,lf.1.2 _ _ _ ka (hit k kr)⟩
  exact eq ▸ q

include real idx ad dc th un in
theorem gh_union_power (ok : M.IsOrdinal κ) (ku : M.mem κ U)
    (pow : M.IsPowerSetOf X κ) : M.mem X U := by
  by_cases ne : ∃ i, M.mem i κ
  · exact gh_union_carrier_member Z real idx ad dc un (gh_union_power_quotient Z real idx ad dc th ok
      ((gh_union_norm_iff Z real idx ad dc th un ok ne).mp ku) pow)
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtain rfl : κ = o := Z.1.eq_of_same_members _ _ fun i =>
    iff_of_false (fun h => ne ⟨i,h⟩) (empty i)
  have su : M.SuccessorOf X κ := by
    intro y
    rw [pow y]
    constructor
    · intro sub
      exact .inr (fun i => iff_of_false (fun h => empty _ (sub _ h)) (empty i))
    rintro (h|eq)
    · exact (empty y h).elim
    exact fun i hi => (eq i).mp hi
  obtain ⟨m,ms,mw⟩ := real.1.1.2 κ ow
  have xw : M.mem X w := su.eq Z.1 ms ▸ mw
  exact gh_parameter_transitive Z un w (gh_union_omega Z real idx ad dc th un) X xw

#print axioms gh_union_eval_iff
#print axioms gh_union_less_iff
#print axioms gh_union_power_quotient
#print axioms gh_union_power
end UltimateL.Intro.RankMarker
