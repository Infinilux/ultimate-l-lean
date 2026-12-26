import ColumnZhuArithmeticRank
import LowHCSecondPure
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

theorem zhuRawDiagram_delta {n}(w f g one d P H F:Term n):
    (zhuRawDiagram_m w f g one d P H F).IsDelta0:=by
  exact .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.iff (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.disj (.atom ..) (rd_entry0_delta_l ..)))))))))))

noncomputable def zhuArithmeticMatrix:Formula 1 15:=
  zhuRawCert_m (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 13) (.bound 14) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)
theorem zhuArithmeticMatrix_closed:zhuArithmeticMatrix.FreeClosed:=
  zhuRawCert_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem zhuArithmeticMatrix_delta:zhuArithmeticMatrix.IsDelta0:=
  .conj (kc_iso_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (zhuRawDiagram_delta ..)))

noncomputable def zhuArithmeticHC:Kh_form_m 8:=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
    (Kh_form_m.of_formula_l zhuArithmeticMatrix zhuArithmeticMatrix_closed)))))))
theorem zhuArithmeticHC_pure:khReads zhuArithmeticHC=false:=kh_of_formula_pure ..

def ZhuArithmeticAt (w z f g one b r d:M.Domain):Prop:=
  ∃c u P H D T F,ZhuRawCert w z f g one b r d c u P H D T F

include Z in
theorem zhu_arithmetic_HC_read {w z f g one b r d:M.Domain}(hw:M.IsOmega w)
    (zh:Kh_counted_d w z)(ph:∀i:Fin 8,Kh_counted_d w (([w,z,f,g,one,b,r,d]:List M.Domain).get i)):
    Kh_truth_d z (Kh_counted_d w) zhuArithmeticHC (fun i=>[w,z,f,g,one,b,r,d].get i)↔
      ZhuArithmeticAt w z f g one b r d:=by
  let tail:Fin 8→M.Domain:=fun i=>[w,z,f,g,one,b,r,d].get i
  have read c u P H D T F (ch:Kh_counted_d w c)(uh:Kh_counted_d w u)(pH:Kh_counted_d w P)
      (hH:Kh_counted_d w H)(dh:Kh_counted_d w D)(th:Kh_counted_d w T)(fh:Kh_counted_d w F):
      Kh_truth_d z (Kh_counted_d w) (Kh_form_m.of_formula_l zhuArithmeticMatrix zhuArithmeticMatrix_closed)
        (Fin.cases c (Fin.cases u (Fin.cases P (Fin.cases H (Fin.cases D (Fin.cases T (Fin.cases F tail)))))))↔
        ZhuRawCert w z f g one b r d c u P H D T F:=by
    refine (kh_delta0_truth_l Z.1 z gh_hc_trans _ zhuArithmeticMatrix_closed zhuArithmeticMatrix_delta _
      (Fin.cases ch (Fin.cases uh (Fin.cases pH (Fin.cases hH (Fin.cases dh (Fin.cases th (Fin.cases fh ph))))))) zh).trans ?_
    exact zhuRawCert_sat_l Z Z _ ..
  change (∃F,Kh_counted_d w F∧∃T,Kh_counted_d w T∧∃D,Kh_counted_d w D∧
    ∃H,Kh_counted_d w H∧∃P,Kh_counted_d w P∧∃u,Kh_counted_d w u∧∃c,Kh_counted_d w c∧
      Kh_truth_d z (Kh_counted_d w) (Kh_form_m.of_formula_l zhuArithmeticMatrix zhuArithmeticMatrix_closed) _)↔_
  constructor
  · rintro ⟨F,fh,T,th,D,dh,H,hH,P,pH,u,uh,c,ch,ok⟩
    exact ⟨c,u,P,H,D,T,F,(read c u P H D T F ch uh pH hH dh th fh).mp ok⟩
  · rintro ⟨c,u,P,H,D,T,F,cert⟩
    obtain ⟨iso,pc,pu,raw⟩:=cert
    obtain ⟨dh,th,fh,ch⟩:=gh_iso_support Z hw iso
    have tr:=iso.2.2.2.1
    have ct: M.mem c T:=(iso.fn_l.bound_l iso.root_l).2
    have ut:= (zhu_raw_pair_components tr ct pc).2
    obtain ⟨pt,ht⟩:=zhu_raw_pair_components tr ut pu
    have uh:=gh_hc_trans T th u ut
    have pH:=gh_hc_trans T th P pt
    have hH:=gh_hc_trans T th H ht
    exact ⟨F,fh,T,th,D,dh,H,hH,P,pH,u,uh,c,ch,(read c u P H D T F ch uh pH hH dh th fh).mpr ⟨iso,pc,pu,raw⟩⟩

#print axioms zhu_arithmetic_HC_read
end UltimateL.RouteCol
