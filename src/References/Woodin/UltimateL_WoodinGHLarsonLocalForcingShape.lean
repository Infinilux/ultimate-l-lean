import UltimateL_WoodinGHLarsonExactDigitRows
import UltimateL_WoodinGHLarsonOrdinalRelabel

/-! The actual partition poset satisfies §9.1 and keeps these laws
under the repository's actual ordinal relabelling. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_partition_forcing_shape
    {w X T H L F S U P Q B τ Y : M.Domain}
    (hw : M.IsOmega w) (realX : ∀ x, M.mem x X → Fn0_d w w x)
    (fam : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B)
    (name : ∀ p n m, GhLarsonNamePair τ p n m ↔ GhLarsonDecidesDigit P w p n m)
    (pY : M.MemberSubset P Y) (sY : M.MemberSubset S Y) :
    GhLarsonForcingShape w Y P Q B τ ∧
      ∀ n, M.mem n w → ∃ i C, GhLarsonExactDigitRow w B τ i C n := by
  obtain ⟨refl,trans,anti⟩ := gh_larson_partition_forcing_order Z code
  refine ⟨⟨pY,?_,refl,trans,anti,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro p q pq
    obtain ⟨pp,qp,_⟩ := (code.order p q).mp pq
    exact ⟨pp,qp⟩
  · exact fun i C iC => sY i ((code.row i C).mp iC).1
  · exact fun i C iC p pc => (((code.row i C).mp iC).2 p).mp pc |>.1
  · intro i C iC
    exact (gh_larson_partition_forcing_rows_dense Z code hw fam.parts iC).1
  · intro i C iC p r pC rp
    exact (gh_larson_partition_forcing_rows_dense Z code hw fam.parts iC).2 p pC r
      ((code.order r p).mp rp).1 rp
  · intro p n m h
    obtain ⟨pp,nw,mw,_⟩ := (name p n m).mp h
    exact ⟨pp,nw,mw⟩
  · intro p q n m h qp
    obtain ⟨_,nw,mw,hn⟩ := (name p n m).mp h
    obtain ⟨qP,_,sub⟩ := (code.order q p).mp qp
    exact (name q n m).mpr ⟨qP,nw,mw,fun x xq => hn x (sub x xq)⟩
  · intro p n m m' h h'
    obtain ⟨pp,_,_,point⟩ := (name p n m).mp h
    obtain ⟨sub,x,xp⟩ := gh_larson_partition_forcing_condition Z code pp
    exact (fn0_function_l K (realX x (sub x xp))).1.2 n m m' (point x xp)
      (((name p n m').mp h').2.2.2 x xp)
  · intro n nw
    obtain ⟨Parts,ps,dp⟩ := fam.digit n nw
    obtain ⟨C,pc⟩ := (code.rowDomain Parts).mp ps
    refine ⟨Parts,C,pc,fun p => (gh_larson_local_digit_row Z code name nw dp pc).trans ⟨?_,?_⟩⟩
    · rintro ⟨m,h⟩
      exact ⟨m,((name p n m).mp h).2.2.1,h⟩
    · rintro ⟨m,_,h⟩
      exact ⟨m,h⟩

include Z in
theorem gh_larson_ordinal_relabel_forcing_shape
    {w α β P S Q B τ ep er Q' B' τ' A Y : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P) (pi : M.IsSetInjective J ep)
    (rf : Fn0_d β S er) (ro : M.IsSetSurjectiveOnto J er β S) (bd : M.IsDomainOf J S B)
    (pA : M.MemberSubset α A) (rA : M.MemberSubset β A)
    (raw : GhLarsonForcingShape w Y P Q B τ)
    (rows : ∀ n, M.mem n w → ∃ i C, GhLarsonExactDigitRow w B τ i C n) :
    GhLarsonForcingShape w A α Q' B' τ' ∧
      ∀ n, M.mem n w → ∃ j R, GhLarsonExactDigitRow w B' τ' j R n := by
  have order {i j p r} (ip : Rd_entry_d i p ep) (jr : Rd_entry_d j r ep) :=
    gh_larson_relabel_order_entry Z rel pf ip jr
  have value {i p n m} (ip : Rd_entry_d i p ep) : GhLarsonNamePair τ' i n m ↔ GhLarsonNamePair τ p n m :=
    gh_larson_relabel_name_entry Z rel pf ip
  have same {i p r} (ip : Rd_entry_d i p ep) (ir : Rd_entry_d i r ep) : p=r :=
    (fn0_function_l K pf).1.2 i p r ip ir
  refine ⟨⟨pA,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j ij
    obtain ⟨p,r,ip,jr,_⟩ := (rel.order i j).mp ij
    exact ⟨(pf.bound_l ip).1,(pf.bound_l jr).1⟩
  · intro i ia
    obtain ⟨p,pp,ip⟩ := pf.2.1 i ia
    exact (order ip ip).mpr (raw.reflexive p pp)
  · intro i j k ij jk
    obtain ⟨p,r,ip,jr,pr⟩ := (rel.order i j).mp ij
    obtain ⟨r',s,jr',ks,rs⟩ := (rel.order j k).mp jk
    obtain rfl := same jr jr'
    exact (order ip ks).mpr (raw.transitive p r s pr rs)
  · intro i j ij ji
    obtain ⟨p,r,ip,jr,pr⟩ := (rel.order i j).mp ij
    have e := raw.antisymm p r pr ((order jr ip).mp ji)
    subst r
    exact pi i j p ip jr
  · intro j R jR
    obtain ⟨s,C,js,_,_⟩ := (rel.rows j R).mp jR
    exact rA j (rf.bound_l js).1
  · intro j R jR i iR
    obtain ⟨_,_,_,_,read⟩ := (rel.rows j R).mp jR
    exact ((read i).mp iR).1
  · intro j R jR i iα
    obtain ⟨s,C,_,sC,read⟩ := (rel.rows j R).mp jR
    obtain ⟨p,pP,ip⟩ := pf.2.1 i iα
    obtain ⟨r,rC,rp⟩ := raw.dense s C sC p pP
    obtain ⟨k,kα,kr⟩ := po r (raw.rowSubset s C sC r rC)
    exact ⟨k,(read k).mpr ⟨kα,r,rC,kr⟩,(order kr ip).mpr rp⟩
  · intro j R jR i k iR ki
    obtain ⟨s,C,_,sC,read⟩ := (rel.rows j R).mp jR
    obtain ⟨_,p,pC,ip⟩ := (read i).mp iR
    obtain ⟨r,p',kr,ip',rp⟩ := (rel.order k i).mp ki
    obtain rfl := same ip ip'
    exact (read k).mpr ⟨(pf.bound_l kr).1,r,raw.openRow s C sC p r pC rp,kr⟩
  · intro i n m h
    obtain ⟨p,ip,pa⟩ := (rel.name i n m).mp h
    exact ⟨(pf.bound_l ip).1,(raw.nameBound p n m pa).2⟩
  · intro i k n m h ki
    obtain ⟨p,ip,pa⟩ := (rel.name i n m).mp h
    obtain ⟨r,p',kr,ip',rp⟩ := (rel.order k i).mp ki
    obtain rfl := same ip ip'
    exact (value kr).mpr (raw.nameOpen p r n m pa rp)
  · intro i n m m' h h'
    obtain ⟨p,ip,mp⟩ := (rel.name i n m).mp h
    exact raw.nameSingle p n m m' mp ((value ip).mp h')
  · intro n nw
    obtain ⟨s,C,sC,row⟩ := rows n nw
    obtain ⟨j,_,js⟩ := ro s ((bd s).mpr ⟨C,sC⟩)
    obtainₛ R,rr := ⟪i ∈ α | ∃ p ∈ C, rd_entry0_sat_l(i,p,ep)⟫ using J
    refine ⟨j,R,(rel.rows j R).mpr ⟨s,C,js,sC,rr⟩,fun i => ⟨?_,?_⟩⟩
    · intro iR
      obtain ⟨_,p,pC,ip⟩ := (rr i).mp iR
      obtain ⟨m,mw,v⟩ := (row p).mp pC
      exact ⟨m,mw,(value ip).mpr v⟩
    · rintro ⟨m,mw,v⟩
      obtain ⟨p,ip,np⟩ := (rel.name i n m).mp v
      exact (rr i).mpr ⟨(pf.bound_l ip).1,p,(row p).mpr ⟨m,mw,np⟩,ip⟩

#print axioms gh_larson_partition_forcing_shape
#print axioms gh_larson_ordinal_relabel_forcing_shape
end UltimateL.Intro.RankMarker
